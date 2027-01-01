import CryptixProofs.CertiWHIR.Exec.Hop3Rom.ProductionRom
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1ParseCore

/-! # Hop 3 Phase 1 circuit entry

Inspect the circuit count, reset the seven cursors, test the circuit
index and execute the checked header parser. The resulting state at
PC 1791 is ready for the node loop. The same guard handles the final
iteration and skips directly to the preprocessing-commitment branch.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 addresses checkAt checkAt_iff)
open private exec_readWitPosLeImm from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Fri
open private Initialize.exec_set from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc ci count nodeCur ranked sp romB2Start : Nat} {fri : FriParams} {innerVk claimDig : Digest64}

namespace Entry

private abbrev t := Hop3ProdRam.t
private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)

def pcs : Hop3Phase1ParseSubPcs where
  assertU32LtPc := addresses.assertU32LtPc
  u32LtBoolPc := b2.ltBoolPc
  log2Pow2Pc := addresses.log2Pow2Pc
  readDig16Pc := addresses.readDig16Pc
  failPc := addresses.failPc

private def readCount :=
  [insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.nCirc ++ emitBeqImm 0 pcs.failPc ++
    emitAssertLeImm pcs.assertU32LtPc Hop3ProdRam.nCirc Hop3ProdRam.maxCirc

private def zero : Nat → List VmInstr
  | 0 => []
  | n+1 => zero n ++ ([insMoviNat 0] ++ emitStoreR0Abs (t n))

def guardCode :=
  emitLoadAbs Hop3ProdRam.nCirc ++ ([insMovFromR0 2] ++ (emitLoadAbs (t 0) ++ [insBeq 2 3588]))

private def setup :=
  emitSetReg 1 0 ++ [insLoadMem (t 10),insStoreMem StdRam.S8,
    insLoadMem (t 11),insStoreMem StdRam.S9,insMoviNat 0,insExt5FromR0,insStoreMem (t 12)]

def main : List VmInstr := readCount ++ (zero 7 ++
  (guardCode ++ (emitP1CircHeader 1235 pcs ++ setup)))

theorem main_length : main.length = 631 := by
  have z : (zero 7).length = 42 := rfl
  rw [main,List.length_append,List.length_append,List.length_append,List.length_append,
    z,emitP1CircHeader_length]
  rfl

end Entry

/-- Check all 631 instructions at entry and the common subroutines on the
same production array used for startup and the later verifier phases. -/
def ProductionRom.checkEntry (prog : Array VmInstr) : Bool :=
  ProductionRom.check prog && checkAt prog 1160 Entry.main

namespace Entry

private structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3Phase1ParseSubsCode prog pcs
  read : CodeAt prog 1160 readCount
  reset : CodeAt prog 1185 (zero 7)
  branch : CodeAt prog 1227 guardCode
  header : CodeAt prog 1235 (emitP1CircHeader 1235 pcs)
  init : CodeAt prog 1782 setup

private theorem checked (ok : ProductionRom.checkEntry prog = true) : Checked prog := by
  obtain ⟨rom,code⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,p2,_,calls,_⟩ := ProductionRom.checked rom
  have sub : Hop3Phase1ParseSubsCode prog pcs :=
    ⟨p2.failTrap,p2.assertOrd,by decide,p2.log2Ord,p2.readDigOrd,
      p2.cAssertU32Lt,calls.cLtBool,p2.cLog2Pow2,p2.cReadDig16⟩
  obtain ⟨rd,c1⟩ := codeAt_split (checkAt_iff.mp code) (n := 25) rfl
  obtain ⟨reset,c2⟩ := codeAt_split c1 (n := 42) rfl
  obtain ⟨branch,c3⟩ := codeAt_split c2 (n := 8) rfl
  obtain ⟨header,init⟩ := codeAt_split c3 (emitP1CircHeader_length _ _)
  exact ⟨sub,rd,reset,branch,header,init⟩

end Entry

namespace Entry

private theorem zero_length (n : Nat) : (zero n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zero,List.length_append,ih,Nat.mul_succ]
    rfl

private theorem exec_zero {n : Nat} (small : n ≤ 7) (code : CodeAt prog pc (zero n)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+6*n) (fun _ => True)
      (fun s u => (∀ i < n, u.mem (t i) = cell 0) ∧
        MemAgreeOn (fun a => ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase+n)) s.mem u.mem) := by
  induction n with
  | zero =>
    intro f s hp _ run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨fun i hi => by omega,memAgreeOn_refl⟩,run⟩
  | succ n ih =>
    obtain ⟨prev,set⟩ := codeAt_split code (zero_length n)
    intro f s hp _ run
    obtain ⟨g,u,hg,hu,pu,⟨saved,frame⟩,ru⟩ := ih (by omega) prev f s hp trivial run
    obtain ⟨j,v,hj,hv,pv,⟨mv,_⟩,rv⟩ :=
      Initialize.exec_set (v := 0) (a := t n)
        (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order; omega)
        set g u pu trivial ru
    refine ⟨j,v,by omega,by omega,by rw [Nat.mul_succ,← Nat.add_assoc]; exact pv,⟨?_,?_⟩,rv⟩
    · intro i hi
      by_cases eq : i = n
      · rw [eq,mv,memWrite_same]
      · rw [mv,memWrite_ne (by unfold t Hop3ProdRam.t; omega),saved _ (by omega)]
    · intro a ha
      rw [mv,memWrite_ne (by unfold t Hop3ProdRam.t; omega),frame _ (by omega)]

private def resetFrame (a : Nat) : Prop :=
  a ≠ Hop3ProdRam.nCirc ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧
    ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase+7)

private theorem exec_reset (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 1160 1227 (fun _ => True)
      (fun s u => ∃ count, 1 ≤ count ∧ count ≤ Hop3ProdRam.maxCirc ∧
        u.mem Hop3ProdRam.nCirc = cell count ∧ (∀ i < 7, u.mem (t i) = cell 0) ∧
        MemAgreeOn resetFrame s.mem u.mem) := by
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,⟨n,pos,lim,read,app⟩,ru⟩ :=
    exec_readWitPosLeImm rom.sub.failTrap rom.sub.assertOrd (by decide) (by decide)
      (by decide) (by decide) rom.sub.cAssertU32Lt rom.read f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨cursors,app'⟩,rv⟩ :=
    exec_zero (by decide) rom.reset g u pu trivial ru
  exact ⟨j,v,by omega,by omega,pv,⟨n,pos,lim,by rw [app' _ (by decide),read],cursors,
    fun a ha => (app' a ha.2.2.2).trans (app a ⟨ha.1,ha.2.1,ha.2.2.1⟩)⟩,rv⟩

private theorem exec_branch (code : CodeAt prog 1227 guardCode)
    (index : ci ≤ count) (small : count ≤ Hop3ProdRam.maxCirc) :
    ExecLeadsP prog pubIo memSize tape 1227 (if ci = count then 3588 else 1235)
      (fun s => s.mem (t 0) = cell ci ∧ s.mem Hop3ProdRam.nCirc = cell count)
      (fun s u => u.mem = s.mem) := by
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨cc,cd⟩ := codeAt_split c2 (n := 3) rfl
  have bound : count < Goldilocks.order := small.trans_lt (by decide)
  intro fuel s hp ⟨idx,cnt⟩ run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) ca fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head cb) f u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) cc g v pv trivial rv
  have same : w.mem = s.mem := by rw [ew,ev,eu]; rfl
  have branch : w.r0 = w.getReg 2 ↔ ci = count := by
    rw [ew,ev,eu]
    simp only [VmState.getReg,VmState.setReg,idx,cnt]
    exact ⟨gl_ofNat_inj_of_lt (index.trans_lt bound) bound,fun h => by rw [h]⟩
  obtain ⟨k,x,hk,hx,rx,jump⟩ :=
    exec_beq_split (rs := 2) (by decide) (by decide) (codeAt_head cd) pw rw'
  rcases jump with ⟨eq,ex⟩ | ⟨ne,ex⟩
  · exact ⟨k,x,by omega,by omega,by rw [ite_eq_left (branch.mp eq),ex],
      by rw [ex]; exact same,rx⟩
  · exact ⟨k,x,by omega,by omega,by rw [ite_eq_right (mt branch.mpr ne),ex],
      by rw [ex]; exact same,rx⟩

private def nodeStart (m : Mem) : Mem :=
  memWrite (memWrite (memWrite m StdRam.S8 (m (t 10))) StdRam.S9 (m (t 11))) (t 12) (cell 0)

private theorem exec_setup (code : CodeAt prog 1782 setup) :
    ExecLeadsP prog pubIo memSize tape 1782 1791 (fun _ => True)
      (fun s u => u.mem = nodeStart s.mem) := by
  obtain ⟨init,moves⟩ := codeAt_split code (n := 2) rfl
  intro f s hp _ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) init f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,⟨_,e2⟩,r2⟩ :=
    exec_loadMem (off := t 10) (codeAt_head moves) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,⟨_,e3⟩,r3⟩ :=
    exec_storeMem (off := StdRam.S8) (moves 1 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,⟨_,e4⟩,r4⟩ :=
    exec_loadMem (off := t 11) (moves 2 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,⟨_,e5⟩,r5⟩ :=
    exec_storeMem (off := StdRam.S9) (moves 3 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ := exec_moviNat 0 (moves 4 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ := exec_ext5FromR0 (moves 5 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨g,u,hg,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_storeMem (off := t 12) (moves 6 (by decide)) f7 s7 p7 trivial r7
  have atAddr (a : Nat) (ha : a < Goldilocks.order) :
      ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
    rw [gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt ha]
  refine ⟨g,u,by omega,by omega,pu,?_,ru⟩
  simp only [eu,e7,e6,e5,e4,e3,e2,e1,VmState.setReg,atAddr _ (by decide : t 10 < Goldilocks.order),
    atAddr _ (by decide : t 11 < Goldilocks.order),atAddr _ (by decide : t 12 < Goldilocks.order),
    atAddr _ (by decide : StdRam.S8 < Goldilocks.order),atAddr _ (by decide : StdRam.S9 < Goldilocks.order)]
  rw [memWrite_ne (by decide)]
  rfl

end Entry

namespace Entry

/-- Startup values consumed by subsequent circuit headers and key validation.
The low arithmetic constants are outside the parser's application frame. -/
structure Live (m : Nat → GoldilocksExt5) (romB2Start : Nat)
    (innerVk claimDig : Digest64) (fri : FriParams) (count : Nat) : Prop where
  mem_sp : m Ram.SP = cell Ram.CALL_STACK_BASE
  mem_b2Next : m Ram.B2_NEXT_H = cell romB2Start
  pubInnerVk_ok : DigestLimbsAt m Hop3ProdRam.pubInnerVk innerVk
  pubClaimDig_ok : DigestLimbsAt m Hop3ProdRam.pubClaimDig claimDig
  fri_ok : Hop3FriRamInv m fri
  pow2_ok : ∀ k ≤ 32, m (Hop3ProdRam.pow2U64+k) = cell (2^k)
  ncirc_pos : 1 ≤ count
  ncirc_le : count ≤ Hop3ProdRam.maxCirc
  mem_nCirc : m Hop3ProdRam.nCirc = cell count

/-- Exact decoded metadata, retaining field addition in the node bound
until a proof rules out wraparound for the current cursor. -/
structure Parsed (m : Nat → GoldilocksExt5) (fri : FriParams)
    (ci nodeCur ranked : Nat) (h : P1CircHeaderRes) : Prop where
  main_pos : 1 ≤ h.mainW
  main_le : h.mainW ≤ Hop3ProdRam.maxWidth
  prep_le : h.prepW ≤ Hop3ProdRam.maxWidth
  degree_lt : h.maxDeg < 1024
  qd_bound : qdSpec h.maxDeg ≤ 2^fri.logBlowup
  qd_width : qdSpec h.maxDeg * 5 ≤ Hop3ProdRam.maxWidth
  group_pos : 1 ≤ h.gsize
  group_le : h.gsize ≤ 8
  nodes : ((Goldilocks.ofNat nodeCur).add h.nodeLenRaw).toNat ≤ Hop3ProdRam.maxNodes
  prefix_lt : h.lkpPrefRaw.toNat < (h.nodeLenRaw.add (Goldilocks.ofNat 1)).toNat
  prep :
    (h.prepH = 0 ∧ h.prepW = 0 ∧ h.prepIdxOpt = none ∧ h.prepLogH = 0 ∧ h.rankedNext = ranked ∧
      m (Hop3ProdRam.circMeta + 16*ci + CmOff.PREP_IDX) = cell 0xFFFF ∧
      m (Hop3ProdRam.circMeta + 16*ci + CmOff.PREP_LOG_H) = cell 0) ∨
    (1 ≤ h.prepW ∧ h.prepH = 2^h.prepLogH ∧ fri.logFinalPolyLen ≤ h.prepLogH ∧
      h.prepLogH + fri.logBlowup ≤ 32 ∧ h.prepIdxOpt = some ranked ∧ h.rankedNext = ranked+1 ∧
      m (Hop3ProdRam.circMeta + 16*ci + CmOff.PREP_IDX) = cell ranked ∧
      m (Hop3ProdRam.circMeta + 16*ci + CmOff.PREP_LOG_H) = cell h.prepLogH)
  main : m (Hop3ProdRam.circMeta + 16*ci + CmOff.MAIN_W) = cell h.mainW
  prep_width : m (Hop3ProdRam.circMeta + 16*ci + CmOff.PREP_W) = cell h.prepW
  prep_height : m (Hop3ProdRam.circMeta + 16*ci + CmOff.PREP_H) = cell h.prepH
  degree : m (Hop3ProdRam.circMeta + 16*ci + CmOff.MAX_DEG) = cell h.maxDeg
  quotient : m (Hop3ProdRam.circMeta + 16*ci + CmOff.QD) = cell (qdSpec h.maxDeg)
  group : m (Hop3ProdRam.circMeta + 16*ci + CmOff.LKP_GSIZE) = cell h.gsize
  node_off : m (Hop3ProdRam.circMeta + 16*ci + CmOff.NODE_OFF) = cell nodeCur
  node_len : m (Hop3ProdRam.circMeta + 16*ci + CmOff.NODE_LEN) = GoldilocksExt5.embed h.nodeLenRaw
  lookup_pref : m (Hop3ProdRam.circMeta + 16*ci + CmOff.LKP_PREF) = GoldilocksExt5.embed h.lkpPrefRaw
  rank : m (t 6) = cell h.rankedNext
  length_tmp : m (t 10) = GoldilocksExt5.embed h.nodeLenRaw
  prefix_tmp : m (t 11) = GoldilocksExt5.embed h.lkpPrefRaw

/-- Entry to the node loop after the header and the three setup stores. -/
structure NodeState (m : Nat → GoldilocksExt5) (romB2Start : Nat)
    (innerVk claimDig : Digest64) (fri : FriParams) (count ci nodeCur ranked : Nat)
    (h : P1CircHeaderRes) : Prop where
  live : Live m romB2Start innerVk claimDig fri count
  index_lt : ci < count
  node_bound : nodeCur ≤ Hop3ProdRam.maxNodes
  rank_bound : ranked ≤ ci
  mem_index : m (t 0) = cell ci
  mem_node : m (t 1) = cell nodeCur
  header : Parsed m fri ci nodeCur ranked h
  node_len : m StdRam.S8 = GoldilocksExt5.embed h.nodeLenRaw
  lookup_prefix : m StdRam.S9 = GoldilocksExt5.embed h.lkpPrefRaw
  zero : m (t 12) = cell 0

structure First (m : Nat → GoldilocksExt5) (romB2Start : Nat)
    (innerVk claimDig : Digest64) (fri : FriParams) (count : Nat) (h : P1CircHeaderRes) : Prop where
  ready : NodeState m romB2Start innerVk claimDig fri count 0 0 0 h
  cursors : ∀ i < 6, m (t i) = cell 0
  node_bound : h.nodeLenRaw.toNat ≤ Hop3ProdRam.maxNodes
  prefix_bound : h.lkpPrefRaw.toNat ≤ h.nodeLenRaw.toNat

def frame (ci a : Nat) : Prop :=
  (StdRam.APP_BASE ≤ a ∨ a = Ram.CONST_ONE) ∧ ¬ (Hop3ProdRam.tBase+6 ≤ a ∧ a < Hop3ProdRam.tBase+13) ∧
    ¬ (Hop3ProdRam.circMeta+16*ci ≤ a ∧ a < Hop3ProdRam.circMeta+16*ci+16)

def initialFrame (a : Nat) : Prop :=
  StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.nCirc ∧
    ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase+13) ∧
    ¬ (Hop3ProdRam.circMeta ≤ a ∧ a < Hop3ProdRam.circMeta+16)

end Entry

namespace Entry

private def beforeCount (a : Nat) := StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.nCirc

private theorem keep_fri {m n : Mem} (keep : MemAgreeOn beforeCount m n)
    (h : Hop3FriRamInv m fri) : Hop3FriRamInv n fri := by
  unfold Hop3FriRamInv
  rw [keep Hop3ProdRam.pLb (by unfold beforeCount; decide),
    keep Hop3ProdRam.pLfp (by unfold beforeCount; decide),
    keep Hop3ProdRam.pMla (by unfold beforeCount; decide),
    keep Hop3ProdRam.pNq (by unfold beforeCount; decide),
    keep Hop3ProdRam.pCpow (by unfold beforeCount; decide),
    keep Hop3ProdRam.pQpow (by unfold beforeCount; decide),
    keep Hop3ProdRam.pLogFinH (by unfold beforeCount; decide),
    keep Hop3ProdRam.pFinPolyLen (by unfold beforeCount; decide)]
  exact h

private theorem keep_pow {m n : Mem} (keep : MemAgreeOn beforeCount m n)
    (h : ∀ k ≤ 32, m (Hop3ProdRam.pow2U64+k) = cell (2^k)) :
    ∀ k ≤ 32, n (Hop3ProdRam.pow2U64+k) = cell (2^k) := by
  intro i hi
  rw [keep _ (by unfold beforeCount StdRam.APP_BASE Hop3ProdRam.nCirc Hop3ProdRam.pow2U64; omega)]
  exact h i hi

private theorem keep_digest {m n : Mem} {base : Nat} {d : Digest64}
    (keep : MemAgreeOn beforeCount m n) (lo : StdRam.APP_BASE ≤ base)
    (hi : base+16 ≤ Hop3ProdRam.nCirc) (h : DigestLimbsAt m base d) :
    DigestLimbsAt n base d := by
  intro i lim
  rw [keep _ (by unfold beforeCount; omega),keep _ (by unfold beforeCount; omega)]
  exact h i lim

private theorem from_startup {m n : Mem}
    (init : Hop3StartupRamInv m romB2Start innerVk claimDig fri)
    (pos : 1 ≤ count) (lim : count ≤ Hop3ProdRam.maxCirc) (num : n Hop3ProdRam.nCirc = cell count)
    (app : MemAgreeOn resetFrame m n) : Live n romB2Start innerVk claimDig fri count := by
  have keep : MemAgreeOn beforeCount m n := by
    intro a ha
    apply app
    unfold beforeCount StdRam.APP_BASE Hop3ProdRam.nCirc at ha
    unfold resetFrame Ram.ARG0 Ram.ARG1 Hop3ProdRam.nCirc Hop3ProdRam.tBase
    omega
  exact ⟨(app _ (by unfold resetFrame; decide)).trans init.mem_sp,
    (app _ (by unfold resetFrame; decide)).trans init.mem_b2Next,
    keep_digest keep (by decide) (by decide) init.pubInnerVk_ok,
    keep_digest keep (by decide) (by decide) init.pubClaimDig_ok,
    keep_fri keep init.fri_ok,keep_pow keep init.pow2_ok,pos,lim,num⟩

private theorem Live.keep {m n : Mem} (input : Live m romB2Start innerVk claimDig fri count)
    (stack : n Ram.SP = cell Ram.CALL_STACK_BASE) (handles : n Ram.B2_NEXT_H = m Ram.B2_NEXT_H)
    (app : MemAgreeOn (frame ci) m n) : Live n romB2Start innerVk claimDig fri count := by
  have lower (a : Nat) (ha : StdRam.APP_BASE ≤ a ∧ a ≤ Hop3ProdRam.nCirc) : frame ci a := by
    unfold Hop3ProdRam.nCirc at ha
    unfold frame Hop3ProdRam.tBase Hop3ProdRam.circMeta
    omega
  have keep : MemAgreeOn beforeCount m n := fun a ha => app a (lower _ ⟨ha.1,ha.2.le⟩)
  exact ⟨stack,handles.trans input.mem_b2Next,
    keep_digest keep (by decide) (by decide) input.pubInnerVk_ok,
    keep_digest keep (by decide) (by decide) input.pubClaimDig_ok,
    keep_fri keep input.fri_ok,keep_pow keep input.pow2_ok,input.ncirc_pos,input.ncirc_le,
    (app _ (lower _ (by decide))).trans input.mem_nCirc⟩

private theorem after_setup {m : Mem} {a : Nat} (ha : StdRam.APP_BASE ≤ a ∨ a = Ram.CONST_ONE)
    (ne : a ≠ t 12) : nodeStart m a = m a := by
  unfold StdRam.APP_BASE Ram.CONST_ONE at ha
  rw [nodeStart,memWrite_ne ne,memWrite_ne (by unfold StdRam.S9; omega),
    memWrite_ne (by unfold StdRam.S8; omega)]

private theorem Parsed.setup {m : Mem} {h : P1CircHeaderRes}
    (input : Parsed m fri ci nodeCur ranked h) :
    Parsed (nodeStart m) fri ci nodeCur ranked h := by
  have keepMeta (off : Nat) : nodeStart m (Hop3ProdRam.circMeta+16*ci+off) =
      m (Hop3ProdRam.circMeta+16*ci+off) :=
    after_setup (by unfold StdRam.APP_BASE Hop3ProdRam.circMeta; omega)
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega)
  refine ⟨input.main_pos,input.main_le,input.prep_le,input.degree_lt,input.qd_bound,input.qd_width,
    input.group_pos,input.group_le,input.nodes,input.prefix_lt,?_,
    (keepMeta CmOff.MAIN_W).trans input.main,
    (keepMeta CmOff.PREP_W).trans input.prep_width,
    (keepMeta CmOff.PREP_H).trans input.prep_height,
    (keepMeta CmOff.MAX_DEG).trans input.degree,
    (keepMeta CmOff.QD).trans input.quotient,
    (keepMeta CmOff.LKP_GSIZE).trans input.group,
    (keepMeta CmOff.NODE_OFF).trans input.node_off,
    (keepMeta CmOff.NODE_LEN).trans input.node_len,
    (keepMeta CmOff.LKP_PREF).trans input.lookup_pref,
    (after_setup (by decide) (by decide)).trans input.rank,
    (after_setup (by decide) (by decide)).trans input.length_tmp,
    (after_setup (by decide) (by decide)).trans input.prefix_tmp⟩
  rw [keepMeta,keepMeta]
  exact input.prep

private theorem in_frame {i : Nat} (small : i < 6) : frame ci (t i) := by
  unfold frame t Hop3ProdRam.t StdRam.APP_BASE Hop3ProdRam.tBase Hop3ProdRam.circMeta
  omega

private theorem open_header {m : Mem} {h : P1CircHeaderRes}
    (input : Parsed m fri ci nodeCur ranked h) :
    nodeStart m StdRam.S8 = GoldilocksExt5.embed h.nodeLenRaw ∧
    nodeStart m StdRam.S9 = GoldilocksExt5.embed h.lkpPrefRaw ∧ nodeStart m (t 12) = cell 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [nodeStart,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same,input.length_tmp]
  · rw [nodeStart,memWrite_ne (by decide),memWrite_same,input.prefix_tmp]
  · rw [nodeStart,memWrite_same]

private theorem counts {m : Mem} {h : P1CircHeaderRes} (header : Parsed m fri ci 0 ranked h) :
    h.nodeLenRaw.toNat ≤ Hop3ProdRam.maxNodes ∧ h.lkpPrefRaw.toNat ≤ h.nodeLenRaw.toNat := by
  have len := header.nodes
  rw [gl_ofNat_zero,gl_zero_add] at len
  have pref := header.prefix_lt
  have small : h.nodeLenRaw.toNat + (Goldilocks.ofNat 1).toNat < Goldilocks.order := by
    rw [gl_ofNat_one,gl_toNat_one]
    unfold Hop3ProdRam.maxNodes at len
    unfold Goldilocks.order
    omega
  rw [gl_add_toNat_of_lt small,gl_ofNat_one,gl_toNat_one] at pref
  exact ⟨len,by omega⟩

end Entry

open Entry

/-- Read the positive circuit count and initialize all seven cursors. -/
theorem ProductionRom.circuit_start (ok : ProductionRom.checkEntry prog = true) :
    ExecLeadsP prog pubIo memSize tape 1160 1227
      (fun s => Hop3StartupRamInv s.mem romB2Start innerVk claimDig fri)
      (fun s u => ∃ count, Live u.mem romB2Start innerVk claimDig fri count ∧
        (∀ i < 7, u.mem (Hop3ProdRam.t i) = GoldilocksExt5.embed (Goldilocks.ofNat 0)) ∧
        MemAgreeOn (fun a => (StdRam.APP_BASE ≤ a ∨ a = Ram.CONST_ONE) ∧ a ≠ Hop3ProdRam.nCirc ∧
          ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase+7)) s.mem u.mem) := by
  intro f s hp init run
  obtain ⟨g,u,hg,hu,pu,⟨num,pos,lim,read,cursors,app⟩,ru⟩ :=
    exec_reset (Entry.checked ok) f s hp trivial run
  refine ⟨g,u,hg,hu,pu,⟨num,from_startup init pos lim read app,cursors,?_⟩,ru⟩
  intro a ha
  unfold StdRam.APP_BASE Ram.CONST_ONE at ha
  exact app _ ⟨ha.2.1,by unfold Ram.ARG0; omega,by unfold Ram.ARG1; omega,ha.2.2⟩

/-- The executed guard terminates at the preprocessing branch exactly on
the final index, otherwise the next header starts at PC 1235. -/
theorem ProductionRom.circuit_guard (ok : ProductionRom.checkEntry prog = true)
    (index : ci ≤ count) (small : count ≤ Hop3ProdRam.maxCirc) :
    ExecLeadsP prog pubIo memSize tape 1227 (if ci = count then 3588 else 1235)
      (fun s => s.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        s.mem Hop3ProdRam.nCirc = GoldilocksExt5.embed (Goldilocks.ofNat count))
      (fun s u => u.mem = s.mem) :=
  exec_branch (Entry.checked ok).branch index small

namespace Entry

private theorem parse (rom : Checked prog) (index : ci < count)
    (bound : nodeCur ≤ Hop3ProdRam.maxNodes) (rank : ranked ≤ ci) :
    ExecLeadsP prog pubIo memSize tape 1235 1782
      (fun s => Live s.mem romB2Start innerVk claimDig fri count ∧ s.mem (t 0) = cell ci ∧
        s.mem (t 1) = cell nodeCur ∧ s.mem (t 6) = cell ranked)
      (fun s u => ∃ h, Parsed u.mem fri ci nodeCur ranked h ∧
        u.mem Ram.SP = cell Ram.CALL_STACK_BASE ∧ u.mem Ram.B2_NEXT_H = s.mem Ram.B2_NEXT_H ∧
        MemAgreeOn (frame ci) s.mem u.mem) := by
  intro f s hp ⟨live,idx,cur,prep⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨h,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,
      h19,h20,h21,h22,h23,stack,handles,one,app⟩,ru⟩ :=
    exec_emitP1CircHeader (sp := Ram.CALL_STACK_BASE) (fri := fri) (pc := 1235)
      (by decide) (index.trans_le live.ncirc_le) bound rank le_rfl (by decide) rom.sub rom.header
      f s hp ⟨live.mem_sp,idx,cur,prep,live.fri_ok,live.pow2_ok⟩ run
  refine ⟨g,u,hg,hu,pu,⟨h,
    ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23⟩,
    stack,handles,?_⟩,ru⟩
  intro a ha
  rcases ha.1 with high | rfl
  · apply app
    unfold frame at ha
    unfold Hop3ProdRam.t
    exact ⟨high,by omega,by omega,by omega,by omega,by omega,by omega,by omega,ha.2.2⟩
  · exact one

private theorem before_nodes {m n : Mem} {h : P1CircHeaderRes}
    (live : Live m romB2Start innerVk claimDig fri count)
    (index : ci < count) (bound : nodeCur ≤ Hop3ProdRam.maxNodes) (rank : ranked ≤ ci)
    (idx : m (t 0) = cell ci) (cur : m (t 1) = cell nodeCur)
    (header : Parsed n fri ci nodeCur ranked h)
    (stack : n Ram.SP = cell Ram.CALL_STACK_BASE) (handles : n Ram.B2_NEXT_H = m Ram.B2_NEXT_H)
    (app : MemAgreeOn (frame ci) m n) :
    NodeState (nodeStart n) romB2Start innerVk claimDig fri count ci nodeCur ranked h ∧
      MemAgreeOn (frame ci) m (nodeStart n) := by
  have preserve : MemAgreeOn (frame ci) m (nodeStart n) := by
    intro a ha
    have ne : a ≠ t 12 := by unfold frame at ha; unfold t Hop3ProdRam.t; omega
    exact (after_setup ha.1 ne).trans (app a ha)
  have ss : nodeStart n Ram.SP = cell Ram.CALL_STACK_BASE := by
    rw [nodeStart,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide),stack]
  have ctr : nodeStart n Ram.B2_NEXT_H = m Ram.B2_NEXT_H := by
    rw [nodeStart,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide),handles]
  obtain ⟨size,pref,zero⟩ := open_header header
  exact ⟨⟨live.keep ss ctr preserve,index,bound,rank,
    (preserve _ (in_frame (by decide))).trans idx,(preserve _ (in_frame (by decide))).trans cur,
    header.setup,size,pref,zero⟩,preserve⟩

end Entry

/-- A nonterminal iteration loads its circuit header and places the raw
node and lookup-prefix bounds in S8 and S9 for the node loop. -/
theorem ProductionRom.circuit_header (ok : ProductionRom.checkEntry prog = true)
    (index : ci < count) (bound : nodeCur ≤ Hop3ProdRam.maxNodes) (rank : ranked ≤ ci) :
    ExecLeadsP prog pubIo memSize tape 1227 1791
      (fun s => Live s.mem romB2Start innerVk claimDig fri count ∧
        s.mem (t 0) = cell ci ∧ s.mem (t 1) = cell nodeCur ∧ s.mem (t 6) = cell ranked)
      (fun s u => ∃ h, NodeState u.mem romB2Start innerVk claimDig fri count ci nodeCur ranked h ∧
        MemAgreeOn (Entry.frame ci) s.mem u.mem) := by
  have rom := Entry.checked ok
  intro f s hp ⟨live,idx,cur,prep⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    ProductionRom.circuit_guard ok index.le live.ncirc_le f s hp ⟨idx,live.mem_nCirc⟩ run
  rw [ite_eq_right (Nat.ne_of_lt index)] at pu
  obtain ⟨j,v,hj,hv,pv,⟨h,header,stack,handles,app⟩,rv⟩ :=
    Entry.parse (romB2Start := romB2Start) (innerVk := innerVk) (claimDig := claimDig)
      (fri := fri) rom index bound rank g u pu
      (by dsimp only; rw [mu]; exact ⟨live,idx,cur,prep⟩) ru
  rw [mu] at handles app
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ := exec_setup rom.init j v pv trivial rv
  exact ⟨k,w,by omega,by omega,pw,⟨h,by
    rw [mw]; exact before_nodes live index bound rank idx cur header stack handles app⟩,rw'⟩

/-- No cursor wraparound can occur at the first circuit. The field bounds
from the header therefore imply ordinary natural bounds on both lengths. -/
theorem ProductionRom.first_circuit (ok : ProductionRom.checkEntry prog = true) :
    ExecLeadsP prog pubIo memSize tape 1160 1791
      (fun s => Hop3StartupRamInv s.mem romB2Start innerVk claimDig fri)
      (fun s u => ∃ count h, Entry.First u.mem romB2Start innerVk claimDig fri count h ∧
        MemAgreeOn Entry.initialFrame s.mem u.mem) := by
  intro f s hp init run
  obtain ⟨g,u,hg,hu,pu,⟨num,live,cursors,first⟩,ru⟩ :=
    ProductionRom.circuit_start (romB2Start := romB2Start) (innerVk := innerVk)
      (claimDig := claimDig) (fri := fri) ok f s hp init run
  obtain ⟨j,v,hj,hv,pv,⟨h,ready,app⟩,rv⟩ :=
    ProductionRom.circuit_header (romB2Start := romB2Start) (innerVk := innerVk)
      (claimDig := claimDig) (fri := fri) (ci := 0) (nodeCur := 0) (ranked := 0)
      ok live.ncirc_pos (by decide) le_rfl g u pu
      ⟨live,cursors 0 (by decide),cursors 1 (by decide),cursors 6 (by decide)⟩ ru
  obtain ⟨len,pref⟩ := counts ready.header
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨num,h,⟨ready,?_,len,pref⟩,?_⟩,rv⟩
  · intro i hi
    exact (app _ (in_frame hi)).trans (cursors i (by omega))
  · intro a ha
    unfold initialFrame at ha
    rw [app _ ⟨.inl ha.1,by omega,ha.2.2.2⟩,first _ ⟨.inl ha.1,ha.2.1,by omega⟩]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Entry.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.circuit_start

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.circuit_guard

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.circuit_header

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.first_circuit

end Cryptix.CertiWHIR.Exec.Hop3Rom

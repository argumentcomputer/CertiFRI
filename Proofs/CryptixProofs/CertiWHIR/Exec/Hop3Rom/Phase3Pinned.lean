import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Word
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Header

/-! # Hop 3 Phase 3 pinned opening reader

After Z₀, the VM visits each shard and its active circuits in order.
It allocates a row for each active circuit and reads one extension
value per pinned column. The final call passes the same contiguous slice
to the shared extension observer.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open private Initialize.exec_set Initialize.exec_inc Initialize.exec_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private ReadState.get_zero ReadState.put_zero ReadState.load
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState
open private Messages.test Messages.exec_test Messages.advance Messages.exec_advance
  Messages.sumTo Messages.exec_sum
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Header.scale Header.exec_scale
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Header

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {pc ci i base cursor pos shard count width : Nat} {sys : System Goldilocks Digest64}
  {pre : BatchPreamble Goldilocks Digest64} {vkMeta : V7VkDigestMeta}

namespace Pins

abbrev Mem := Nat → GoldilocksExt5
abbrev Row := Array GoldilocksExt5
abbrev Shard := Array Row
abbrev Batch := Array Shard
abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev t := Hop3ProdRam.t
private abbrev exec (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) :=
  ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape

def slicePc := 19040

private def zero (k : Nat) := [insMoviNat 0] ++ emitStoreR0Abs (t k)
private def clearPair (k : Nat) := zero k ++ emitStoreR0Abs (t (k+1))
private def shardStart := Header.scale Hop3ProdRam.maxCirc 0 (t 2) ++ clearPair 3

private def activeTest := Messages.sumTo (t 2) (t 3) (t 5) ++
  (emitLoadIdx Hop3ProdRam.hdrActive (t 5) ++ emitBeqImm 0 7454)

private def offset := Messages.sumTo (t 2) (t 4) (t 5) ++
  emitStoreR0IdxFrom Hop3ProdRam.pinnedOff (t 5) (t 1)

private def loadWidth (field : Nat) := emitLoadCm Hop3ProdRam.circMeta (t 3) field

private def widths := loadWidth CmOff.PREP_W ++ (emitStoreR0Abs (t 6) ++
  (loadWidth CmOff.MAIN_W ++ ([insMovFromR0 2] ++ (emitLoadAbs (t 6) ++
    ([insAddR 2] ++ emitStoreR0Abs (t 6))))))

private def capacity := Messages.sumTo (t 1) (t 6) StdRam.S0 ++
  (emitAssertLeImm ProductionRom.addresses.assertU32LtPc StdRam.S0 Hop3ProdRam.maxPinned ++ zero 7)

private def colTest := emitSetReg 1 0 ++
  [insLoadMem (t 6),insMovFromR0 2,insLoadMem (t 7),insBeq 2 7445]

private def readCol := [insAddi 1,insExt5FromR0,insStoreMem (t 7),insLoadMem (t 1),
  insMovFromR0 2,insAddi 1,insExt5FromR0,insStoreMem (t 1),insReadWitExt5,insMovToR0 2,
  insMovFromR0 1,insStoreMem Hop3ProdRam.pinnedVals,insJmp 7426]

private def movePos := emitLoadAbs (t 4) ++ ([insAddi 1] ++ emitStoreR0Abs (t 4))

private def call := emitSetReg 1 0 ++ [insMoviNat Hop3ProdRam.pinnedVals,insExt5FromR0,
  insStoreMem Ram.ARG0,insLoadMem (t 1),insStoreMem Ram.ARG1,insJal slicePc]

def main := clearPair 0 ++ (Messages.test Hop3ProdRam.nShards (t 0) 7474 ++
  (shardStart ++ (Messages.test Hop3ProdRam.nCirc (t 3) 7464 ++ (activeTest ++
    (offset ++ (widths ++ (capacity ++ (colTest ++ (readCol ++ (movePos ++
      (Messages.advance (t 3) 7309 ++ (Messages.advance (t 0) 7281 ++ call))))))))))))

theorem main_length : main.length = 212 := by rfl

end Pins

def ProductionRom.checkPinned (prog : Array VmInstr) : Bool :=
  ProductionRom.checkSample prog && checkAt prog 7270 Pins.main

namespace Pins

private structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3Phase2SubsCode prog ProductionRom.addresses
  init : CodeAt prog 7270 (clearPair 0)
  testShard : CodeAt prog 7281 (Messages.test Hop3ProdRam.nShards (t 0) 7474)
  openShard : CodeAt prog 7289 shardStart
  testCircuit : CodeAt prog 7309 (Messages.test Hop3ProdRam.nCirc (t 3) 7464)
  active : CodeAt prog 7317 activeTest
  setOffset : CodeAt prog 7340 offset
  sizes : CodeAt prog 7365 widths
  cap : CodeAt prog 7392 capacity
  guardAt : CodeAt prog 7426 colTest
  read : CodeAt prog 7432 readCol
  posInc : CodeAt prog 7445 movePos
  circuitInc : CodeAt prog 7454 (Messages.advance (t 3) 7309)
  shardInc : CodeAt prog 7464 (Messages.advance (t 0) 7281)
  observe : CodeAt prog 7474 call

private theorem checked (ok : ProductionRom.checkPinned prog = true) : Checked prog := by
  obtain ⟨prev,rom⟩ := Bool.and_eq_true_iff.mp ok
  simp only [ProductionRom.checkSample,ProductionRom.checkMessages,ProductionRom.checkObserve,
    Bool.and_eq_true] at prev
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := prev
  obtain ⟨_,_,_,sub,_⟩ := ProductionRom.checked base
  obtain ⟨a0,c1⟩ := codeAt_split (checkAt_iff.mp rom) (n := 11) rfl
  obtain ⟨a1,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨a2,c3⟩ := codeAt_split c2 (n := 20) rfl
  obtain ⟨a3,c4⟩ := codeAt_split c3 (n := 8) rfl
  obtain ⟨a4,c5⟩ := codeAt_split c4 (n := 23) rfl
  obtain ⟨a5,c6⟩ := codeAt_split c5 (n := 25) rfl
  obtain ⟨a6,c7⟩ := codeAt_split c6 (n := 27) rfl
  obtain ⟨a7,c8⟩ := codeAt_split c7 (n := 34) rfl
  obtain ⟨a8,c9⟩ := codeAt_split c8 (n := 6) rfl
  obtain ⟨a9,c10⟩ := codeAt_split c9 (n := 13) rfl
  obtain ⟨a10,c11⟩ := codeAt_split c10 (n := 9) rfl
  obtain ⟨a11,c12⟩ := codeAt_split c11 (n := 10) rfl
  obtain ⟨a12,a13⟩ := codeAt_split c12 (n := 10) rfl
  exact ⟨sub,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩

end Pins

namespace Pins

def rowValues (rows : List Row) := rows.flatMap Array.toList

def values (shards : List Shard) := shards.flatMap (fun rows => rowValues rows.toList)

def flat (pins : Batch) : Array GoldilocksExt5 := (values pins.toList).toArray

/-- The contiguous array has the same order as the installed verifier's
message, including shards with different activation bitmaps. -/
theorem flat_message (pins : Batch) :
    pinnedMessage (F := Goldilocks) (D := Digest64) pins = (flat pins).toList.map .ext := by
  simp only [pinnedMessage,flat,values,rowValues,List.toList_toArray,List.map_flatMap]

def RowOffsets (m : Mem) (base cursor : Nat) : List Row → Prop
  | [] => True
  | r::rs => m (Hop3ProdRam.pinnedOff+base) = cell cursor ∧
    RowOffsets m (base+1) (cursor+r.size) rs

def Offsets (m : Mem) (base cursor : Nat) : List Shard → Prop
  | [] => True
  | r::rs => RowOffsets m base cursor r.toList ∧
    Offsets m (base+Hop3ProdRam.maxCirc) (cursor+(rowValues r.toList).length) rs

structure Stored (m : Mem) (pins : Batch) : Prop where
  cap : (flat pins).size ≤ Hop3ProdRam.maxPinned
  cells : ∀ i (hi : i < (flat pins).size),
    m (Hop3ProdRam.pinnedVals+i) = (flat pins)[i]'hi
  offsets : Offsets m 0 0 pins.toList

private def region (slot cursor a : Nat) : Prop :=
  a ≠ StdRam.S0 ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧
    ¬ (t 0 ≤ a ∧ a < t 8) ∧
    ¬ (Hop3ProdRam.pinnedOff+slot ≤ a ∧ a < Hop3ProdRam.pinnedVals) ∧
    ¬ (Hop3ProdRam.pinnedVals+cursor ≤ a ∧ a < Hop3ProdRam.pinnedVals+Hop3ProdRam.maxPinned)

/-- Apart from the call arguments, only the width scratch cell, loop
temporaries and the two pinned tables are mutable. -/
def frame (a : Nat) := region 0 0 a

private theorem widen {a slot slot' cur cur' : Nat} (valid : region slot cur a)
    (off : slot ≤ slot') (addr : cur ≤ cur') : region slot' cur' a := by
  unfold region at *
  omega

private theorem temp {a slot cur k : Nat} (valid : region slot cur a) (lim : k < 8) : a ≠ t k := by
  have range := valid.2.2.2.1
  unfold t Hop3ProdRam.t at range ⊢
  omega

private theorem low {a : Nat} (h : a < 100) : frame a := by
  unfold frame region t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.S0 Ram.ARG0 Ram.ARG1
    Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals
  omega

theorem preserve_draw {m u : Mem} {c : V7Challenger} (app : MemAgreeOn frame m u)
    (input : Sample.AfterDraw tape m c) : Sample.AfterDraw tape u c := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,input.pos_le,input.full,input.empty,input.absorbDomain,
    input.squeezeDomain,input.round_one⟩
  · rw [app _ (low (by decide)),input.absorb]
  · rw [app _ (low (by decide)),input.squeeze]
  · rw [app _ (low (by decide)),input.state]
  · rw [app _ (low (by decide)),input.round]
  · rw [app _ (low (by decide)),input.ctr]
  · rw [app _ (low (by decide)),input.dirty]
  · rw [app _ (low (by decide)),input.pending]
  · rw [app _ (low (by decide)),input.index]
  · intro j hj
    rw [app _ (low (by unfold Ram.CH_WORDS; omega)),input.words j hj]

private def Cells (m : Mem) (start : Nat) (vs : List GoldilocksExt5) :=
  ∀ j (hj : j < vs.length), m (Hop3ProdRam.pinnedVals+start+j) = vs[j]'hj

private theorem cells_append {m : Mem} {vs ws : List GoldilocksExt5}
    (first : Cells m cursor vs) (last : Cells m (cursor+vs.length) ws) :
    Cells m cursor (vs ++ ws) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases early : j < vs.length
  · rw [List.getElem_append_left early]
    exact first j early
  · rw [List.getElem_append_right (by omega),
      show Hop3ProdRam.pinnedVals+cursor+j =
        Hop3ProdRam.pinnedVals+(cursor+vs.length)+(j-vs.length) by omega]
    exact last _ (by omega)

private theorem cells_keep {m u : Mem} {vs : List GoldilocksExt5} {slot : Nat}
    (input : Cells m cursor vs)
    (app : MemAgreeOn (region slot (cursor+vs.length)) m u) : Cells u cursor vs := by
  intro j hj
  rw [app _ (by
    unfold region StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase
      Hop3ProdRam.pinnedVals Hop3ProdRam.pinnedOff
    omega)]
  exact input _ hj

private theorem offset_keep {m u : Mem} {rows : List Row} {slot cur : Nat}
    (input : RowOffsets m base cursor rows)
    (app : MemAgreeOn (region slot cur) m u) (high : base+rows.length ≤ slot)
    (endOff : slot ≤ 256) : RowOffsets u base cursor rows := by
  induction rows generalizing base cursor with
  | nil => trivial
  | cons r rs ih =>
    rw [List.length_cons] at high
    obtain ⟨first,rest⟩ := input
    refine ⟨?_,ih rest (by omega)⟩
    rw [app _ (by
      unfold region StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase
        Hop3ProdRam.pinnedVals Hop3ProdRam.pinnedOff
      omega),first]

end Pins

namespace Pins

private theorem exec_clear {k : Nat} (small : k < 4)
    (code : CodeAt prog pc (clearPair k)) :
    exec prog pubIo tape pc (pc+11) (fun _ => True)
      (fun s u => u.mem = memWrite (memWrite s.mem (t k) (cell 0)) (t (k+1)) (cell 0)) := by
  obtain ⟨set,put⟩ := codeAt_split code (n := 6) rfl
  have ord (i : Nat) (hi : i < 5) : t i < Goldilocks.order := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order
    omega
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zero⟩,ru⟩ :=
    Initialize.exec_set (a := t k) (v := 0) (ord _ (by omega)) set f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,_⟩,rv⟩ := Initialize.exec_zero (ord _ (by omega)) put g u pu zero ru
  rw [mu] at mv
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,mv,rv⟩

private theorem exec_col_guard (rom : Checked prog) (le : i ≤ width)
    (cap : width ≤ Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7426 (if i = width then 7445 else 7432)
      (fun s => s.mem (t 7) = cell i ∧ s.mem (t 6) = cell width)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧ u.r0 = Goldilocks.ofNat i) := by
  obtain ⟨init,ops⟩ := codeAt_split rom.guardAt (n := 2) rfl
  intro f s hp ⟨index,num⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) init f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv,_,read,_⟩,rv⟩ :=
    ReadState.get_zero (by decide) (codeAt_head ops) g u pu (by rw [eu]; rfl) ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_movFromR0 2 (by decide) (ops 1 (by decide)) j v pv trivial rv
  obtain ⟨l,x,hl,hx,px,⟨mx,zx,_,count,reg⟩,rx⟩ :=
    ReadState.get_zero (a := t 7) (by decide) (ops 2 (by decide)) k w pw
      (by rw [ew]; exact zv) rw'
  have mu : u.mem = s.mem := by rw [eu]; rfl
  have mw : w.mem = s.mem := by rw [ew]; exact mv.trans mu
  rw [mu,num] at read
  rw [mw,index] at count
  rw [mw] at mx
  have cmp : x.r0 = x.getReg 2 ↔ i = width := by
    have rx2 : x.r2 = Goldilocks.ofNat width := by rw [reg,ew]; exact read
    change x.r0 = x.r2 ↔ _
    rw [rx2,count]
    have ord := cap.trans_lt (by decide : Hop3ProdRam.maxPinned < Goldilocks.order)
    exact ⟨gl_ofNat_inj_of_lt (le.trans_lt ord) ord,fun h => by rw [h]; rfl⟩
  obtain ⟨r,z,hr,hz,rz,jump⟩ :=
    exec_beq_split (rs := 2) (target := 7445) (by decide) (by decide) (ops 3 (by decide)) px rx
  rcases jump with ⟨eq,ez⟩|⟨ne,ez⟩
  · exact ⟨r,z,by omega,by omega,by rw [ite_eq_left (cmp.mp eq),ez],
      by rw [ez]; exact ⟨mx,zx,count⟩,rz⟩
  · exact ⟨r,z,by omega,by omega,by rw [ite_eq_right (mt cmp.mpr ne),ez],
      by rw [ez]; exact ⟨mx,zx,count⟩,rz⟩

private theorem exec_col (rom : Checked prog) (small : cursor < Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7432 7426
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.r0 = Goldilocks.ofNat i ∧ s.mem (t 1) = cell cursor)
      (fun s u => u.mem = memWrite (memWrite (memWrite s.mem (t 7) (cell (i+1)))
        (t 1) (cell (cursor+1))) (Hop3ProdRam.pinnedVals+cursor) (tape.witExt5 (s.step+8))) := by
  have ops := rom.read
  unfold readCol at ops
  intro f s hp ⟨zero,index,offset⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ := exec_addi 1 (codeAt_head ops) f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ := exec_ext5FromR0 (ops 1 (by decide)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,⟨_,e3⟩,r3⟩ :=
    exec_storeMem (off := t 7) (ops 2 (by decide)) f2 s2 p2 trivial r2
  have addr7 : (s2.r1.add (Goldilocks.ofNat (t 7))).toNat = t 7 := by rw [e2,e1,zero]; rfl
  rw [addr7] at e3
  have m3 : s3.mem = memWrite s.mem (t 7) (cell (i+1)) := by
    rw [e3,e2,e1,index,gl_add_ofNat_eq]
  obtain ⟨f4,s4,hf4,hs4,p4,⟨_,e4⟩,r4⟩ :=
    exec_loadMem (off := t 1) (ops 3 (by decide)) f3 s3 p3 trivial r3
  have addr1 : (s3.r1.add (Goldilocks.ofNat (t 1))).toNat = t 1 := by rw [e3,e2,e1,zero]; rfl
  rw [addr1] at e4
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_movFromR0 2 (by decide) (ops 4 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ := exec_addi 1 (ops 5 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ := exec_ext5FromR0 (ops 6 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨f8,s8,hf8,hs8,p8,⟨_,e8⟩,r8⟩ :=
    exec_storeMem (off := t 1) (ops 7 (by decide)) f7 s7 p7 trivial r7
  have addr1' : (s7.r1.add (Goldilocks.ofNat (t 1))).toNat = t 1 := by
    rw [e7,e6,e5,e4]; exact addr1
  rw [addr1'] at e8
  have val3 : s3.mem (t 1) = cell cursor := by rw [m3,memWrite_ne (by decide),offset]
  have m8 : s8.mem = memWrite s3.mem (t 1) (cell (cursor+1)) := by
    simp only [e8,e7,e6,e5,e4,VmState.setReg,val3,cell,GoldilocksExt5.embed,gl_add_ofNat_eq]
  have reg : s8.r2 = Goldilocks.ofNat cursor := by rw [e8,e7,e6,e5,e4,val3]; rfl
  have step : s8.step = s.step+8 := by rw [e8,e7,e6,e5,e4,e3,e2,e1]; rfl
  obtain ⟨f9,s9,hf9,hs9,p9,e9,r9⟩ := exec_readWitExt5 (ops 8 (by decide)) f8 s8 p8 trivial r8
  obtain ⟨f10,s10,hf10,hs10,p10,e10,r10⟩ :=
    exec_movToR0 2 (by decide) (ops 9 (by decide)) f9 s9 p9 trivial r9
  obtain ⟨f11,s11,hf11,hs11,p11,e11,r11⟩ :=
    exec_movFromR0 1 (by decide) (ops 10 (by decide)) f10 s10 p10 trivial r10
  obtain ⟨f12,s12,hf12,hs12,p12,⟨_,e12⟩,r12⟩ :=
    exec_storeMem (off := Hop3ProdRam.pinnedVals) (ops 11 (by decide)) f11 s11 p11 trivial r11
  have loc : (s11.r1.add (Goldilocks.ofNat Hop3ProdRam.pinnedVals)).toNat =
      Hop3ProdRam.pinnedVals+cursor := by
    simp only [e11,e10,e9,VmState.setReg,VmState.getReg,reg,gl_add_ofNat_eq]
    rw [gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxPinned at small
                                 unfold Goldilocks.order Hop3ProdRam.pinnedVals; omega),Nat.add_comm]
  rw [loc] at e12
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jmp (target := 7426) (by decide) (ops 12 (by decide)) f12 s12 p12 trivial r12
  exact ⟨g,u,by omega,by omega,pu,by rw [eu,e12,e11,e10,e9,m8,m3,step]; rfl,ru⟩

end Pins

namespace Pins

private def colFrame (cur a : Nat) :=
  a ≠ t 1 ∧ a ≠ t 7 ∧
    ¬ (Hop3ProdRam.pinnedVals+cur ≤ a ∧ a < Hop3ProdRam.pinnedVals+Hop3ProdRam.maxPinned)

private theorem exec_columns (rom : Checked prog) (cap : width ≤ Hop3ProdRam.maxPinned)
    (remaining : Nat) (eq : i+remaining = width) (fit : cursor+remaining ≤ Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7426 7445
      (fun s => s.mem (t 1) = cell cursor ∧ s.mem (t 6) = cell width ∧ s.mem (t 7) = cell i)
      (fun s u => ∃ vs, vs.length = remaining ∧ Cells u.mem cursor vs ∧
        u.mem (t 1) = cell (cursor+remaining) ∧ MemAgreeOn (colFrame cursor) s.mem u.mem) := by
  induction remaining generalizing cursor i with
  | zero =>
    have done : i = width := eq
    subst i
    intro f s hp ⟨cur,num,idx⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
      exec_col_guard rom le_rfl cap f s hp ⟨idx,num⟩ run
    rw [ite_eq_left rfl] at pu
    exact ⟨g,u,hg,hu,pu,⟨[],rfl,fun _ h => by simp at h,
      by rw [mu,cur,Nat.add_zero],by rw [mu]; exact memAgreeOn_refl⟩,ru⟩
  | succ r ih =>
    intro f s hp ⟨cur,num,idx⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨mu,zero,val⟩,ru⟩ :=
      exec_col_guard (i := i) rom (by omega) cap f s hp ⟨idx,num⟩ run
    rw [ite_eq_right (show i ≠ width by omega)] at pu
    obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
      exec_col (i := i) (cursor := cursor) rom (by omega) g u pu
        ⟨zero,val,by rw [mu,cur]⟩ ru
    rw [mu] at mw
    have low (q : Nat) (small : q < 8) : t q ≠ Hop3ProdRam.pinnedVals+cursor := by
      unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.pinnedVals; omega
    obtain ⟨l,z,hl,hz,pz,⟨vs,len,cells,final,keep⟩,rz⟩ :=
      ih (i := i+1) (cursor := cursor+1) (by omega) (by omega) k w pw
        ⟨by rw [mw,memWrite_ne (low _ (by decide)),memWrite_same],
         by rw [mw,memWrite_ne (low _ (by decide)),memWrite_ne (by decide),memWrite_ne (by decide),num],
         by rw [mw,memWrite_ne (low _ (by decide)),memWrite_ne (by decide),memWrite_same]⟩ rw'
    let head := tape.witExt5 (u.step+8)
    have first : Cells z.mem cursor [head] := by
      intro j hj
      have j0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst j
      rw [Nat.add_zero,keep _ ⟨(low _ (by decide)).symm,(low _ (by decide)).symm,by omega⟩,
        mw,memWrite_same]
      rfl
    rw [show cursor+1+r = cursor+(r+1) by omega] at final
    refine ⟨l,z,by omega,by omega,pz,
      ⟨head::vs,by rw [List.length_cons,len],cells_append first cells,final,?_⟩,rz⟩
    intro a ha
    obtain ⟨n1,n7,range⟩ := ha
    rw [keep _ ⟨n1,n7,by omega⟩,mw,memWrite_ne (by omega),memWrite_ne n1,memWrite_ne n7]

private abbrev cm (ci field : Nat) := Hop3ProdRam.circMeta+16*ci+field

private structure Inputs (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) : Prop where
  shard_limit : pre.headers.size ≤ 8
  circuit_limit : sys.circuits.size ≤ Hop3ProdRam.maxCirc
  shards : m Hop3ProdRam.nShards = cell pre.headers.size
  circuits : m Hop3ProdRam.nCirc = cell sys.circuits.size
  flags : ∀ j (hj : j < pre.headers.size), pre.headers[j].active.size = sys.circuits.size ∧
    ∀ k, k < sys.circuits.size →
      m (Hop3ProdRam.hdrActive+j*Hop3ProdRam.maxCirc+k) =
        cell (if pre.headers[j].active.getD k false then 1 else 0)
  widths : ∀ k, k < sys.circuits.size → ∃ fixed main,
    fixed ≤ Hop3ProdRam.maxWidth ∧ main ≤ Hop3ProdRam.maxWidth ∧
    pinnedWidth sys k = fixed+main ∧
    m (cm k CmOff.PREP_W) = cell fixed ∧ m (cm k CmOff.MAIN_W) = cell main

private theorem inputs {m : Mem} (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) : Inputs m sys pre := by
  refine ⟨p2.shards_le,p1.ncirc_le,p2.mem_nShards,p1.mem_nCirc,?_,?_⟩
  · intro j hj
    obtain ⟨act,_,_,_,flags,_⟩ := p2.shards_ok j hj
    exact ⟨act.1,flags⟩
  · intro j hj
    have row := p1.circuits_ok j hj
    refine ⟨_,_,row.prepW_le,row.mainW_le,?_,row.cm_prepW,row.cm_mainW⟩
    have atIndex : sys.circuits.getD j default = sys.circuits[j] := by simp [Array.getD,hj]
    rw [pinnedWidth,pinnedFixedWidth,atIndex]
    rcases row.prep_spec with ⟨_,zero,noneAt,_⟩|⟨_,_,_,_,_,_,someAt,_⟩
    · rw [noneAt,zero]; rfl
    · rw [someAt]; rfl

private theorem inputs_keep {m u : Mem} {slot cur : Nat} (data : Inputs m sys pre)
    (app : MemAgreeOn (region slot cur) m u) : Inputs u sys pre := by
  have stable (a : Nat) (ha : frame a) := app _ (widen ha (Nat.zero_le _) (Nat.zero_le _))
  refine ⟨data.shard_limit,data.circuit_limit,
    (stable _ (by unfold frame region; decide)).trans data.shards,
    (stable _ (by unfold frame region; decide)).trans data.circuits,?_,?_⟩
  · intro j hj
    obtain ⟨length,bits⟩ := data.flags j hj
    refine ⟨length,fun k hk => (stable _ ?_).trans (bits k hk)⟩
    have hs := data.shard_limit
    have hc := data.circuit_limit
    unfold Hop3ProdRam.maxCirc at hc
    unfold frame region StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase
      Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc
    omega
  · intro j hj
    obtain ⟨fixed,main,p,m,eq,fp,mp⟩ := data.widths j hj
    have hc := data.circuit_limit
    unfold Hop3ProdRam.maxCirc at hc
    have kept (field : Nat) (small : field < 16) : frame (cm j field) := by
      unfold frame region StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase
        Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals cm Hop3ProdRam.circMeta
      omega
    exact ⟨fixed,main,p,m,eq,(stable _ (kept _ (by decide))).trans fp,
      (stable _ (kept _ (by decide))).trans mp⟩

end Pins

namespace Pins

variable {fixed mainWidth : Nat}

private theorem exec_active_test {active : Bool} (rom : Checked prog)
    (bound : base+ci < 256) :
    exec prog pubIo tape 7317 (if active then 7340 else 7454)
      (fun s => s.mem (t 2) = cell base ∧ s.mem (t 3) = cell ci ∧
        s.mem (Hop3ProdRam.hdrActive+base+ci) = cell (if active then 1 else 0))
      (fun s u => u.mem = memWrite s.mem (t 5) (cell (base+ci))) := by
  obtain ⟨sum,c1⟩ := codeAt_split rom.active (n := 13) rfl
  obtain ⟨read,branch⟩ := codeAt_split c1 (n := 6) rfl
  intro f s hp ⟨off,index,bit⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Messages.exec_sum (x := base) (y := ci) (by decide) (by decide) (by decide)
      sum f s hp ⟨off,index⟩ run
  have addr : (u.mem (t 5)).c0.toNat + Hop3ProdRam.hdrActive = Hop3ProdRam.hdrActive+base+ci := by
    rw [mu,memWrite_same]
    change (Goldilocks.ofNat (base+ci)).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (bound.trans (by decide))]
    omega
  obtain ⟨k,v,hk,hv,pv,⟨_,_,val,mv,_⟩,rv⟩ :=
    exec_emitLoadIdx (by decide) read g u pu
      (by dsimp only; rw [addr]; unfold Hop3ProdRam.hdrActive Goldilocks.order; omega) ru
  rw [addr,mu,memWrite_ne (by unfold Hop3ProdRam.hdrActive t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
    bit] at val
  change v.r0 = Goldilocks.ofNat (if active then 1 else 0) at val
  obtain ⟨l,w,hl,hw,rw',jump⟩ := exec_emitBeqImm_split (by decide) branch pv rv
  have split : v.r0 = Goldilocks.ofNat 0 ↔ active = false := by
    rw [val]
    cases active <;> decide
  rcases jump with ⟨eq,ew⟩|⟨ne,ew⟩
  · exact ⟨l,w,by omega,by omega,by rw [split.mp eq,ew]; rfl,by rw [ew]; exact mv.trans mu,rw'⟩
  · have yes : active = true := by cases active with
      | true => rfl
      | false => exact False.elim (ne (split.mpr rfl))
    exact ⟨l,w,by omega,by omega,by rw [yes,ew]; rfl,by rw [ew]; exact mv.trans mu,rw'⟩

private theorem exec_offset (rom : Checked prog) (bound : base+pos < 256) :
    exec prog pubIo tape 7340 7365
      (fun s => s.mem (t 1) = cell cursor ∧ s.mem (t 2) = cell base ∧ s.mem (t 4) = cell pos)
      (fun s u => u.mem = memWrite (memWrite s.mem (t 5) (cell (base+pos)))
        (Hop3ProdRam.pinnedOff+(base+pos)) (cell cursor)) := by
  obtain ⟨sum,put⟩ := codeAt_split rom.setOffset (n := 13) rfl
  intro f s hp ⟨cur,off,index⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Messages.exec_sum (x := base) (y := pos) (by decide) (by decide) (by decide)
      sum f s hp ⟨off,index⟩ run
  have addr : (u.mem (t 5)).c0.toNat + Hop3ProdRam.pinnedOff = Hop3ProdRam.pinnedOff+(base+pos) := by
    rw [mu,memWrite_same]
    change (Goldilocks.ofNat (base+pos)).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (bound.trans (by decide)),Nat.add_comm]
  obtain ⟨k,v,hk,hv,pv,⟨_,mv,_⟩,rv⟩ :=
    exec_emitStoreR0IdxFrom (by decide) (by decide) put g u pu
      (by dsimp only; rw [addr]; unfold Hop3ProdRam.pinnedOff Goldilocks.order; omega) ru
  rw [addr,mu,memWrite_ne (by decide),cur] at mv
  exact ⟨k,v,hk.trans hg,hu.trans hv,pv,mv,rv⟩

private theorem exec_width_read {n field : Nat}
    (small : ci < Hop3ProdRam.maxCirc) (lim : field < 16)
    (code : CodeAt prog pc (loadWidth field)) :
    exec prog pubIo tape pc (pc+6)
      (fun s => s.mem (t 3) = cell ci ∧ s.mem (cm ci field) = cell n)
      (fun s u => u.mem = s.mem ∧ u.r0 = Goldilocks.ofNat n) := by
  intro f s hp ⟨idx,width⟩ run
  have addr : 16*(s.mem (t 3)).c0.toNat + (Hop3ProdRam.circMeta+field) = cm ci field := by
    rw [idx]
    change 16*(Goldilocks.ofNat ci).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (small.trans (by decide))]
    unfold cm
    omega
  obtain ⟨g,u,hg,hu,pu,⟨_,_,val,mu,_⟩,ru⟩ :=
    exec_emitLoadCm (by decide) code f s hp (by
      dsimp only; rw [addr]; unfold Hop3ProdRam.maxCirc at small
      unfold cm Hop3ProdRam.circMeta Goldilocks.order; omega) run
  rw [addr,width] at val
  exact ⟨g,u,hg,hu,pu,⟨mu,val⟩,ru⟩

private theorem exec_widths (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc) :
    exec prog pubIo tape 7365 7392
      (fun s => s.mem (t 3) = cell ci ∧ s.mem (cm ci CmOff.PREP_W) = cell fixed ∧
        s.mem (cm ci CmOff.MAIN_W) = cell mainWidth)
      (fun s u => u.mem = memWrite s.mem (t 6) (cell (fixed+mainWidth))) := by
  obtain ⟨ld,c1⟩ := codeAt_split rom.sizes (n := 6) rfl
  obtain ⟨put,c2⟩ := codeAt_split c1 (n := 5) rfl
  obtain ⟨rd,c3⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨mov,c4⟩ := codeAt_split c3 (n := 1) rfl
  obtain ⟨load,c5⟩ := codeAt_split c4 (n := 3) rfl
  obtain ⟨add,store⟩ := codeAt_split c5 (n := 1) rfl
  intro f s hp ⟨index,fp,mp⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,val⟩,ru⟩ :=
    exec_width_read (n := fixed) small (by decide) ld f s hp ⟨index,fp⟩ run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs (by decide) put g u pu trivial ru
  have mv : v.mem = memWrite s.mem (t 6) (cell fixed) := by rw [ev,mu,val]
  obtain ⟨l,w,hl,hw,pw,⟨mw,val'⟩,rw'⟩ :=
    exec_width_read (n := mainWidth) small (by decide) rd k v pv
      ⟨by rw [mv,memWrite_ne (by decide),index],by
        rw [mv,memWrite_ne (by unfold cm Hop3ProdRam.circMeta t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          mp]⟩ rv
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) l w pw trivial rw'
  obtain ⟨b,x,hb,hx,px,ex,rx⟩ := exec_emitLoadAbs (by decide) load r z pz trivial rz
  obtain ⟨d,y,hd,hy,py,ey,ry⟩ := exec_addR 2 (by decide) (codeAt_head add) b x px trivial rx
  obtain ⟨o,q,ho,hq,pq,eq,rq⟩ := exec_emitStoreR0Abs (by decide) store d y py trivial ry
  refine ⟨o,q,by omega,by omega,pq,?_,rq⟩
  simp only [eq,ey,ex,ez,VmState.getReg,VmState.setReg,val',mw,mv,memWrite_same,cell,
    GoldilocksExt5.embed,gl_add_ofNat_eq]
  funext a
  by_cases same : a = t 6
  · rw [same,memWrite_same,memWrite_same]
  · rw [memWrite_ne same,memWrite_ne same,memWrite_ne same]

private theorem exec_capacity (rom : Checked prog) (bound : cursor ≤ Hop3ProdRam.maxPinned)
    (small : width ≤ 1024) :
    exec prog pubIo tape 7392 7426
      (fun s => s.mem (t 1) = cell cursor ∧ s.mem (t 6) = cell width)
      (fun s u => cursor+width ≤ Hop3ProdRam.maxPinned ∧ u.mem (t 7) = cell 0 ∧
        MemAgreeOn (fun a => a ≠ StdRam.S0 ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ t 7) s.mem u.mem) := by
  obtain ⟨sum,c1⟩ := codeAt_split rom.cap (n := 13) rfl
  obtain ⟨test,start⟩ := codeAt_split c1 (n := 15) rfl
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Messages.exec_sum (x := cursor) (y := width) (by decide) (by decide) (by decide)
      sum f s hp input run
  obtain ⟨k,v,hk,hv,pv,⟨fit,app⟩,rv⟩ :=
    exec_emitAssertLeImm rom.sub.failTrap rom.sub.assertOrd (by decide) (by decide)
      (by decide) rom.sub.cAssertU32Lt test g u pu trivial ru
  rw [mu,memWrite_same] at fit
  change (Goldilocks.ofNat (cursor+width)).toNat ≤ _ at fit
  rw [gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxPinned at bound; unfold Goldilocks.order; omega)] at fit
  obtain ⟨l,z,hl,hz,pz,⟨mz,_⟩,rz⟩ :=
    Initialize.exec_set (a := t 7) (v := 0) (by decide) start k v pv trivial rv
  exact ⟨l,z,by omega,by omega,pz,⟨fit,by rw [mz,memWrite_same],
    fun a ha => by rw [mz,memWrite_ne ha.2.2.2,app _ ⟨ha.2.1,ha.2.2.1⟩,mu,memWrite_ne ha.1]⟩,rz⟩

end Pins

namespace Pins

private def hold (slot cursor a : Nat) :=
  region slot cursor a ∨ a = t 0 ∨ a = t 2 ∨ a = t 3

private def prepareFrame (slot a : Nat) :=
  a ≠ StdRam.S0 ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ t 5 ∧ a ≠ t 6 ∧ a ≠ t 7 ∧
    a ≠ Hop3ProdRam.pinnedOff+slot

private theorem prepare_keep {slot a : Nat} (bound : slot < 256) (ha : hold slot cursor a) :
    prepareFrame slot a := by
  rcases ha with ha|rfl|rfl|rfl
  · exact ⟨ha.1,ha.2.1,ha.2.2.1,temp ha (by decide),temp ha (by decide),temp ha (by decide),
      by have h := ha.2.2.2.2.1; unfold Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals at *; omega⟩
  all_goals
    unfold prepareFrame StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.pinnedOff
    omega

private theorem temp_prepare {slot k : Nat} (small : k < 5) : prepareFrame slot (t k) := by
  unfold prepareFrame StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.pinnedOff
  omega

private theorem hold_column {slot a : Nat} (ha : hold slot cursor a) : colFrame cursor a := by
  rcases ha with ha|rfl|rfl|rfl
  · exact ⟨temp ha (by decide),temp ha (by decide),ha.2.2.2.2.2⟩
  all_goals unfold colFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.pinnedVals; omega

private theorem exec_prepare {fixed mainWidth : Nat} (rom : Checked prog)
    (bound : base+pos < 256) (idx : ci < Hop3ProdRam.maxCirc)
    (cap : cursor ≤ Hop3ProdRam.maxPinned) (small : fixed+mainWidth ≤ 1024) :
    exec prog pubIo tape 7340 7426
      (fun s => s.mem (t 1) = cell cursor ∧ s.mem (t 2) = cell base ∧
        s.mem (t 3) = cell ci ∧ s.mem (t 4) = cell pos ∧
        s.mem (cm ci CmOff.PREP_W) = cell fixed ∧ s.mem (cm ci CmOff.MAIN_W) = cell mainWidth)
      (fun s u => cursor+(fixed+mainWidth) ≤ Hop3ProdRam.maxPinned ∧
        u.mem (Hop3ProdRam.pinnedOff+(base+pos)) = cell cursor ∧
        u.mem (t 6) = cell (fixed+mainWidth) ∧ u.mem (t 7) = cell 0 ∧
        MemAgreeOn (prepareFrame (base+pos)) s.mem u.mem) := by
  intro f s hp ⟨cur,off,index,position,fp,mp⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_offset (cursor := cursor) rom bound f s hp ⟨cur,off,position⟩ run
  have keepMeta (field : Nat) (low : field < 16) : u.mem (cm ci field) = s.mem (cm ci field) := by
    unfold Hop3ProdRam.maxCirc at idx
    rw [mu,memWrite_ne (by unfold cm Hop3ProdRam.circMeta Hop3ProdRam.pinnedOff; omega),
      memWrite_ne (by unfold cm t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega)]
  have indexU : u.mem (t 3) = cell ci := by
    rw [mu,memWrite_ne (temp_prepare (by decide)).2.2.2.2.2.2,memWrite_ne (by decide),index]
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ :=
    exec_widths (fixed := fixed) (mainWidth := mainWidth) rom idx g u pu
      ⟨indexU,(keepMeta _ (by decide)).trans fp,(keepMeta _ (by decide)).trans mp⟩ ru
  have now (a : Nat) (ha : prepareFrame (base+pos) a) : v.mem a = s.mem a := by
    obtain ⟨_,_,_,n5,n6,_,no⟩ := ha
    rw [mv,memWrite_ne n6,mu,memWrite_ne no,memWrite_ne n5]
  obtain ⟨l,w,hl,hw,pw,⟨fit,zero,app⟩,rw'⟩ :=
    exec_capacity rom cap small k v pv
      ⟨(now _ (temp_prepare (by decide))).trans cur,by rw [mv,memWrite_same]⟩ rv
  refine ⟨l,w,by omega,by omega,pw,⟨fit,?_,?_,zero,?_⟩,rw'⟩
  · rw [app _ (by
      unfold Hop3ProdRam.pinnedOff StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
      mv,memWrite_ne (by unfold Hop3ProdRam.pinnedOff t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
      mu,memWrite_same]
  · rw [app _ (by decide),mv,memWrite_same]
  · intro a ha
    rw [app _ ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.2.2.1⟩,now _ ha]

private theorem exec_active (rom : Checked prog) (idx : ci < sys.circuits.size)
    (bound : base+pos < 256) (cap : cursor ≤ Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7340 7454
      (fun s => Inputs s.mem sys pre ∧ s.mem (t 1) = cell cursor ∧ s.mem (t 2) = cell base ∧
        s.mem (t 3) = cell ci ∧ s.mem (t 4) = cell pos)
      (fun s u => ∃ r : Row, r.size = pinnedWidth sys ci ∧ cursor+r.size ≤ Hop3ProdRam.maxPinned ∧
        u.mem (Hop3ProdRam.pinnedOff+(base+pos)) = cell cursor ∧ Cells u.mem cursor r.toList ∧
        u.mem (t 1) = cell (cursor+r.size) ∧ u.mem (t 4) = cell (pos+1) ∧
        MemAgreeOn (hold (base+pos) cursor) s.mem u.mem) := by
  intro f s hp ⟨data,cur,off,index,position⟩ run
  obtain ⟨fixed,mainWidth,b1,b2,sz,fp,mp⟩ := data.widths ci idx
  unfold Hop3ProdRam.maxWidth at b1 b2
  obtain ⟨g,u,hg,hu,pu,⟨fit,saved,size,zero,app⟩,ru⟩ :=
    exec_prepare (fixed := fixed) (mainWidth := mainWidth) rom bound
      (idx.trans_le data.circuit_limit) cap (by omega) f s hp ⟨cur,off,index,position,fp,mp⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨vs,len,values',next,keep⟩,rv⟩ :=
    exec_columns (i := 0) (width := fixed+mainWidth) rom (by omega) (fixed+mainWidth)
      (Nat.zero_add _) fit g u pu ⟨(app _ (temp_prepare (by decide))).trans cur,size,zero⟩ ru
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ := Initialize.exec_inc (v := pos) (a := t 4)
    (by decide) rom.posInc k v pv
    (by dsimp only; rw [keep _ (by
          unfold colFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.pinnedVals; omega),
        app _ (temp_prepare (by decide)),position]) rv
  have rowLen : vs.toArray.size = fixed+mainWidth := by rw [List.size_toArray,len]
  refine ⟨l,w,by omega,by omega,pw,⟨vs.toArray,rowLen.trans sz.symm,by rw [rowLen]; exact fit,
    ?_,?_,by rw [rowLen,mw,memWrite_ne (by decide),next],by rw [mw,memWrite_same],?_⟩,rw'⟩
  · rw [mw,memWrite_ne (by unfold Hop3ProdRam.pinnedOff t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
      keep _ (by unfold colFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.pinnedVals
                   Hop3ProdRam.pinnedOff; omega),saved]
  · rw [List.toList_toArray]
    intro a ha
    rw [mw,memWrite_ne (by unfold Hop3ProdRam.pinnedVals t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
    exact values' a ha
  · intro a ha
    have ne : a ≠ t 4 := by
      rcases ha with h|rfl|rfl|rfl
      · exact temp h (by decide)
      all_goals decide
    rw [mw,memWrite_ne ne,keep _ (hold_column ha),app _ (prepare_keep bound ha)]

end Pins

namespace Pins

private def remaining (bits : Array Bool) (ci : Nat) :=
  ((List.range bits.size).drop ci).filter (fun k => bits.getD k false)

private theorem remaining_step {bits : Array Bool} (lim : ci < bits.size) :
    remaining bits ci = if bits.getD ci false then ci :: remaining bits (ci+1)
      else remaining bits (ci+1) := by
  unfold remaining
  rw [List.drop_eq_getElem_cons (show ci < (List.range bits.size).length by simpa using lim),
    List.getElem_range,List.filter_cons]

private def Matches (sys : System Goldilocks Digest64) (idx : List Nat) (rows : List Row) :=
  rows.length = idx.length ∧ ∀ j k : Nat, idx[j]? = some k →
    ∃ row : Row, rows[j]? = some row ∧ row.size = pinnedWidth sys k

private theorem matches_cons {idx : List Nat} {rows : List Row} {r : Row}
    (width : r.size = pinnedWidth sys ci) (tail : Matches sys idx rows) :
    Matches sys (ci::idx) (r::rows) := by
  refine ⟨by rw [List.length_cons,List.length_cons,tail.1],?_⟩
  intro j k eq
  cases j with
  | zero =>
    have same : ci = k := Option.some.inj eq
    subst k
    exact ⟨r,rfl,width⟩
  | succ j => exact tail.2 j k eq

private theorem matches_ok {bits : Array Bool} {rows : List Row}
    (shape : Matches sys (remaining bits 0) rows) : shardPinsOk sys bits rows.toArray = true := by
  have list : remaining bits 0 = Cryptix.CertiFRI.Stark.activeIndices bits := by
    rw [remaining,List.drop_zero]; rfl
  rw [list] at shape
  simp only [shardPinsOk,Bool.and_eq_true,beq_iff_eq,List.size_toArray,List.all_eq_true]
  refine ⟨shape.1,?_⟩
  rintro ⟨ci,j⟩ hj
  obtain ⟨r,read,sz⟩ := shape.2 j ci (List.mem_zipIdx_iff_getElem?.mp hj)
  simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,read,Option.getD_some,sz]

private abbrev shardBase (shard : Nat) := shard*Hop3ProdRam.maxCirc

private structure Current (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (shard ci pos cursor : Nat) : Prop where
  data : Inputs m sys pre
  shardIdx : m (t 0) = cell shard
  cur : m (t 1) = cell cursor
  base : m (t 2) = cell (shardBase shard)
  circuit : m (t 3) = cell ci
  position : m (t 4) = cell pos

private theorem slot_bound {m : Mem} (data : Inputs m sys pre) (hs : shard < pre.headers.size)
    (hi : ci < sys.circuits.size) (le : pos ≤ ci) : shardBase shard+pos < 256 := by
  have sc := data.shard_limit
  have nc := data.circuit_limit
  unfold Hop3ProdRam.maxCirc at nc
  unfold shardBase Hop3ProdRam.maxCirc
  omega

private theorem exec_bitmap (rom : Checked prog) (hs : shard < pre.headers.size)
    (hi : ci < sys.circuits.size) :
    exec prog pubIo tape 7317
      (if pre.headers[shard].active.getD ci false then 7340 else 7454)
      (fun s => Current s.mem sys pre shard ci pos cursor)
      (fun s u => Current u.mem sys pre shard ci pos cursor ∧ MemAgreeOn (fun a => a ≠ t 5) s.mem u.mem) := by
  intro f s hp live run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_active_test (base := shardBase shard) (ci := ci)
      (active := pre.headers[shard].active.getD ci false) rom
      (slot_bound live.data hs hi le_rfl) f s hp ⟨live.base,live.circuit,(live.data.flags _ hs).2 _ hi⟩ run
  have app : MemAgreeOn (region 0 0) s.mem u.mem :=
    fun a ha => by rw [mu,memWrite_ne (temp ha (by decide))]
  exact ⟨g,u,hg,hu,pu,⟨⟨inputs_keep live.data app,
    by rw [mu,memWrite_ne (by decide),live.shardIdx],
    by rw [mu,memWrite_ne (by decide),live.cur],
    by rw [mu,memWrite_ne (by decide),live.base],
    by rw [mu,memWrite_ne (by decide),live.circuit],
    by rw [mu,memWrite_ne (by decide),live.position]⟩,
    fun a ha => by rw [mu,memWrite_ne ha]⟩,ru⟩

private theorem advance (rom : Checked prog) :
    exec prog pubIo tape 7454 7309
      (fun s => Current s.mem sys pre shard ci pos cursor)
      (fun s u => Current u.mem sys pre shard (ci+1) pos cursor ∧ MemAgreeOn (fun a => a ≠ t 3) s.mem u.mem) := by
  intro f s hp live run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := Messages.exec_advance (i := ci) (by decide) (by decide)
    rom.circuitInc f s hp live.circuit run
  have app : MemAgreeOn (region 0 0) s.mem u.mem :=
    fun a ha => by rw [mu,memWrite_ne (temp ha (by decide))]
  exact ⟨g,u,hg,hu,pu,⟨⟨inputs_keep live.data app,
    by rw [mu,memWrite_ne (by decide),live.shardIdx],
    by rw [mu,memWrite_ne (by decide),live.cur],
    by rw [mu,memWrite_ne (by decide),live.base],
    by rw [mu,memWrite_same],
    by rw [mu,memWrite_ne (by decide),live.position]⟩,
    fun a ha => by rw [mu,memWrite_ne ha]⟩,ru⟩

private theorem exec_hit (rom : Checked prog) (hs : shard < pre.headers.size)
    (hi : ci < sys.circuits.size) (le : pos ≤ ci) (cap : cursor ≤ Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7340 7309
      (fun s => Current s.mem sys pre shard ci pos cursor)
      (fun s u => ∃ r : Row, r.size = pinnedWidth sys ci ∧ cursor+r.size ≤ Hop3ProdRam.maxPinned ∧
        u.mem (Hop3ProdRam.pinnedOff+(shardBase shard+pos)) = cell cursor ∧ Cells u.mem cursor r.toList ∧
        Current u.mem sys pre shard (ci+1) (pos+1) (cursor+r.size) ∧
        MemAgreeOn (region (shardBase shard+pos) cursor) s.mem u.mem) := by
  intro f s hp live run
  obtain ⟨g,u,hg,hu,pu,⟨r,size,fit,saved,values',cur,position,app⟩,ru⟩ :=
    exec_active (pre := pre) rom hi (slot_bound live.data hs hi le) cap f s hp
      ⟨live.data,live.cur,live.base,live.circuit,live.position⟩ run
  have kept : MemAgreeOn (region (shardBase shard+pos) cursor) s.mem u.mem :=
    fun a ha => app _ (.inl ha)
  have next : Current u.mem sys pre shard ci (pos+1) (cursor+r.size) :=
    ⟨inputs_keep live.data kept,(app _ (.inr (.inl rfl))).trans live.shardIdx,cur,
      (app _ (.inr (.inr (.inl rfl)))).trans live.base,
      (app _ (.inr (.inr (.inr rfl)))).trans live.circuit,position⟩
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ := Messages.exec_advance (i := ci) (by decide) (by decide)
    rom.circuitInc g u pu next.circuit ru
  have all : MemAgreeOn (region (shardBase shard+pos) cursor) u.mem v.mem :=
    fun a ha => by rw [mv,memWrite_ne (temp ha (by decide))]
  refine ⟨k,v,hk.trans hg,hu.trans hv,pv,⟨r,size,fit,?_,?_,?_,memAgreeOn_trans kept all⟩,rv⟩
  · rw [mv,memWrite_ne (by unfold Hop3ProdRam.pinnedOff t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
      saved]
  · intro j hj
    rw [mv,memWrite_ne (by unfold Hop3ProdRam.pinnedVals t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
    exact values' j hj
  · exact ⟨inputs_keep next.data all,by rw [mv,memWrite_ne (by decide),next.shardIdx],
      by rw [mv,memWrite_ne (by decide),next.cur],by rw [mv,memWrite_ne (by decide),next.base],
      by rw [mv,memWrite_same],by rw [mv,memWrite_ne (by decide),next.position]⟩

end Pins

namespace Pins

private theorem exec_circuits (rom : Checked prog) (hs : shard < pre.headers.size)
    (left : Nat) (eq : ci+left = sys.circuits.size) (le : pos ≤ ci)
    (cap : cursor ≤ Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7309 7464
      (fun s => Current s.mem sys pre shard ci pos cursor)
      (fun s u => ∃ rows : List Row,
        Matches sys (remaining pre.headers[shard].active ci) rows ∧
        rows.length ≤ left ∧ cursor+(rowValues rows).length ≤ Hop3ProdRam.maxPinned ∧
        u.mem (t 0) = cell shard ∧ u.mem (t 1) = cell (cursor+(rowValues rows).length) ∧
        Cells u.mem cursor (rowValues rows) ∧ RowOffsets u.mem (shardBase shard+pos) cursor rows ∧
        MemAgreeOn (region (shardBase shard+pos) cursor) s.mem u.mem) := by
  induction left generalizing ci pos cursor with
  | zero =>
    intro f s hp live run
    have full : ci = sys.circuits.size := eq
    have size := (live.data.flags shard hs).1
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.testCircuit full.le
        (live.data.circuit_limit.trans_lt (by decide)) f s hp ⟨live.circuit,live.data.circuits⟩ run
    rw [ite_eq_left full] at pu
    have empty : remaining pre.headers[shard].active ci = [] := by
      unfold remaining
      rw [size,full,List.drop_of_length_le (by simp),List.filter_nil]
    refine ⟨g,u,hg,hu,pu,⟨[],?_,le_rfl,cap,by rw [mu,live.shardIdx],
      by rw [mu]; exact live.cur,fun _ h => by simp [rowValues] at h,trivial,?_⟩,ru⟩
    · rw [empty]
      exact ⟨rfl,fun _ _ h => by simp at h⟩
    · rw [mu]; exact memAgreeOn_refl
  | succ r ih =>
    intro f s hp live run
    have idx : ci < sys.circuits.size := by omega
    have lim := idx.trans_eq (live.data.flags shard hs).1.symm
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) rom.testCircuit idx.le
        (live.data.circuit_limit.trans_lt (by decide)) f s hp ⟨live.circuit,live.data.circuits⟩ run
    rw [ite_eq_right (Nat.ne_of_lt idx)] at pu
    obtain ⟨k,v,hk,hv,pv,⟨ready,app⟩,rv⟩ :=
      exec_bitmap (pos := pos) (cursor := cursor) rom hs idx g u pu
        (by dsimp only; rw [mu]; exact live) ru
    rw [mu] at app
    have keep (a : Nat) (ha : region (shardBase shard+pos) cursor a) :
        v.mem a = s.mem a := by
      exact app a (temp ha (by decide))
    by_cases enabled : pre.headers[shard].active.getD ci false = true
    · rw [ite_eq_left enabled] at pv
      obtain ⟨l,w,hl,hw,pw,⟨row,size,fit,off,vals,current,app'⟩,rw'⟩ :=
        exec_hit rom hs idx le cap k v pv ready rv
      obtain ⟨o,z,ho,hz,pz,⟨rows,shape,bound,room,sh,cur,values',offsets,tail⟩,rz⟩ :=
        ih (ci := ci+1) (pos := pos+1) (cursor := cursor+row.size)
          (by omega) (by omega) fit l w pw current rw'
      have slotLim := slot_bound live.data hs idx le
      have old : region (shardBase shard+(pos+1)) (cursor+row.size)
          (Hop3ProdRam.pinnedOff+(shardBase shard+pos)) := by
        unfold region StdRam.S0 Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase
          Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals
        omega
      have cells : Cells z.mem cursor (rowValues (row::rows)) := by
        rw [rowValues,List.flatMap_cons]
        apply cells_append
        · apply cells_keep (slot := shardBase shard+(pos+1)) vals
          rw [Array.length_toList]
          exact tail
        · rw [Array.length_toList]; exact values'
      have length : cursor+(rowValues (row::rows)).length =
          cursor+row.size+(rowValues rows).length := by
        rw [rowValues,List.flatMap_cons,List.length_append,Array.length_toList,Nat.add_assoc]
        rfl
      refine ⟨o,z,by omega,by omega,pz,⟨row::rows,?_,by rw [List.length_cons]; omega,
        by rw [length]; exact room,sh,by rw [length]; exact cur,cells,
        ⟨(tail _ old).trans off,offsets⟩,?_⟩,rz⟩
      · rw [remaining_step lim,ite_eq_left enabled]
        exact matches_cons size shape
      · intro a ha
        rw [tail _ (widen ha (by omega) (by omega)),app' _ ha,keep _ ha]
    · rw [ite_eq_right enabled] at pv
      obtain ⟨l,w,hl,hw,pw,⟨current,app'⟩,rw'⟩ :=
        advance (sys := sys) (pre := pre) (ci := ci) (shard := shard) (pos := pos)
          (cursor := cursor) rom k v pv ready rv
      obtain ⟨o,z,ho,hz,pz,⟨rows,shape,bound,room,sh,cur,values',offsets,tail⟩,rz⟩ :=
        ih (ci := ci+1) (pos := pos) (cursor := cursor)
          (by omega) (by omega) cap l w pw current rw'
      refine ⟨o,z,by omega,by omega,pz,⟨rows,?_,by omega,room,sh,cur,values',offsets,?_⟩,rz⟩
      · rw [remaining_step lim,ite_eq_right enabled]
        exact shape
      · intro a ha
        rw [tail _ ha,app' _ (temp ha (by decide)),keep _ ha]

end Pins

namespace Pins

private structure BatchState (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (shard cursor : Nat) : Prop where
  data : Inputs m sys pre
  index : m (t 0) = cell shard
  cur : m (t 1) = cell cursor

private theorem exec_shard (rom : Checked prog) (hs : shard < pre.headers.size)
    (cap : cursor ≤ Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7289 7281
      (fun s => BatchState s.mem sys pre shard cursor)
      (fun s u => ∃ rows : Shard, shardPinsOk sys pre.headers[shard].active rows = true ∧
        rows.size ≤ Hop3ProdRam.maxCirc ∧ cursor+(rowValues rows.toList).length ≤ Hop3ProdRam.maxPinned ∧
        BatchState u.mem sys pre (shard+1) (cursor+(rowValues rows.toList).length) ∧
        Cells u.mem cursor (rowValues rows.toList) ∧ RowOffsets u.mem (shardBase shard) cursor rows.toList ∧
        MemAgreeOn (region (shardBase shard) cursor) s.mem u.mem) := by
  obtain ⟨scale,zero⟩ := codeAt_split rom.openShard (n := 9) rfl
  intro f s hp live run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Header.exec_scale (j := shard) (by decide) scale f s hp live.index run
  rw [Nat.zero_add,Nat.mul_comm Hop3ProdRam.maxCirc shard] at mu
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ := exec_clear (by decide) zero g u pu trivial ru
  rw [mu] at mv
  have app : MemAgreeOn (region (shardBase shard) cursor) s.mem v.mem := by
    intro a ha
    rw [mv,memWrite_ne (temp ha (by decide)),memWrite_ne (temp ha (by decide)),
      memWrite_ne (temp ha (by decide))]
  have ready : Current v.mem sys pre shard 0 0 cursor := by
    refine ⟨inputs_keep live.data app,?_,?_,?_,?_,?_⟩
    · rw [mv,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide),live.index]
    · rw [mv,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_ne (by decide),live.cur]
    · rw [mv,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
    · rw [mv,memWrite_ne (by decide),memWrite_same]
    · rw [mv,memWrite_same]
  obtain ⟨l,w,hl,hw,pw,⟨rows,shape,sizes,room,index,cur,cells,offsets,keep⟩,rw'⟩ :=
    exec_circuits (ci := 0) (pos := 0) rom hs sys.circuits.size (Nat.zero_add _) le_rfl cap
      k v pv ready rv
  obtain ⟨r,z,hr,hz,pz,mz,rz⟩ := Messages.exec_advance (i := shard)
    (by decide) (by decide) rom.shardInc l w pw index rw'
  have after : MemAgreeOn (region (shardBase shard+Hop3ProdRam.maxCirc) (cursor+(rowValues rows).length))
      w.mem z.mem := fun a ha => by rw [mz,memWrite_ne (temp ha (by decide))]
  have total : MemAgreeOn (region (shardBase shard) cursor) s.mem z.mem := by
    intro a ha
    rw [mz,memWrite_ne (temp ha (by decide)),keep _ ha,app _ ha]
  refine ⟨r,z,by omega,by omega,pz,⟨rows.toArray,matches_ok shape,?_,?_,?_,?_,?_,total⟩,rz⟩
  · rw [List.size_toArray]
    exact sizes.trans live.data.circuit_limit
  · rw [List.toList_toArray]
    exact room
  · rw [List.toList_toArray]
    exact ⟨inputs_keep live.data total,by rw [mz,memWrite_same],by rw [mz,memWrite_ne (by decide),cur]⟩
  · rw [List.toList_toArray]
    exact cells_keep cells after
  · rw [List.toList_toArray]
    apply offset_keep offsets after
    · exact Nat.add_le_add_left (sizes.trans live.data.circuit_limit) _
    · have lim := live.data.shard_limit
      unfold shardBase Hop3ProdRam.maxCirc; omega

private def Valid (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (shard : Nat) (shards : List Shard) : Prop :=
  (((pre.headers.toList.drop shard).zip shards).all
    (fun p => shardPinsOk sys p.1.active p.2)) = true

private theorem exec_shards (rom : Checked prog)
    (left : Nat) (eq : shard+left = pre.headers.size) (cap : cursor ≤ Hop3ProdRam.maxPinned) :
    exec prog pubIo tape 7281 7474
      (fun s => BatchState s.mem sys pre shard cursor)
      (fun s u => ∃ shards : List Shard, shards.length = left ∧ Valid sys pre shard shards ∧
        cursor+(values shards).length ≤ Hop3ProdRam.maxPinned ∧
        u.mem (t 1) = cell (cursor+(values shards).length) ∧
        Cells u.mem cursor (values shards) ∧ Offsets u.mem (shardBase shard) cursor shards ∧
        MemAgreeOn (region (shardBase shard) cursor) s.mem u.mem) := by
  induction left generalizing shard cursor with
  | zero =>
    intro f s hp live run
    have done : shard = pre.headers.size := eq
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := Messages.exec_test
      (by decide) (by decide) (by decide) rom.testShard done.le
      (live.data.shard_limit.trans_lt (by decide)) f s hp ⟨live.index,live.data.shards⟩ run
    rw [ite_eq_left done] at pu
    exact ⟨g,u,hg,hu,pu,⟨[],rfl,by simp [Valid],cap,by rw [mu]; exact live.cur,
      fun _ h => by simp [values] at h,trivial,by rw [mu]; exact memAgreeOn_refl⟩,ru⟩
  | succ r ih =>
    intro f s hp live run
    have hs : shard < pre.headers.size := by omega
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := Messages.exec_test
      (by decide) (by decide) (by decide) rom.testShard hs.le
      (live.data.shard_limit.trans_lt (by decide)) f s hp ⟨live.index,live.data.shards⟩ run
    rw [ite_eq_right (Nat.ne_of_lt hs)] at pu
    obtain ⟨k,v,hk,hv,pv,⟨head,shape,size,fit,ready,cells,offsets,app⟩,rv⟩ :=
      exec_shard (sys := sys) rom hs cap g u pu (by dsimp only; rw [mu]; exact live) ru
    rw [mu] at app
    obtain ⟨l,w,hl,hw,pw,⟨tail,len,shapes,room,idx,rest,links,keep⟩,rw'⟩ :=
      ih (shard := shard+1) (cursor := cursor+(rowValues head.toList).length) (by omega) fit k v pv ready rv
    have eqBase : shardBase (shard+1) = shardBase shard+Hop3ProdRam.maxCirc := Nat.succ_mul _ _
    rw [eqBase] at links keep
    have total : cursor+(values (head::tail)).length =
        cursor+(rowValues head.toList).length+(values tail).length := by
      rw [values,List.flatMap_cons,List.length_append,Nat.add_assoc]; rfl
    refine ⟨l,w,by omega,by omega,pw,⟨head::tail,by rw [List.length_cons,len],?_,
      by rw [total]; exact room,by rw [total]; exact idx,?_,⟨?_,links⟩,?_⟩,rw'⟩
    · unfold Valid
      have h : shard < pre.headers.toList.length := by simpa using hs
      rw [List.drop_eq_getElem_cons h,Array.getElem_toList,List.zip_cons_cons,List.all_cons]
      exact Bool.and_eq_true_iff.mpr ⟨shape,shapes⟩
    · rw [values,List.flatMap_cons]
      exact cells_append (cells_keep cells keep) rest
    · apply offset_keep offsets keep
      · rw [Array.length_toList]
        exact Nat.add_le_add_left size _
      · have lim := live.data.shard_limit
        unfold shardBase Hop3ProdRam.maxCirc; omega
    · intro a ha
      rw [keep _ (widen ha (by omega) (by omega)),app _ ha]

end Pins

namespace Pins

private theorem rows_unchanged {m u : Mem} {rows : List Row}
    (same : ∀ a, Hop3ProdRam.pinnedOff ≤ a → u a = m a)
    (stored : RowOffsets m base cursor rows) : RowOffsets u base cursor rows := by
  induction rows generalizing base cursor with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨value,rest⟩ := stored
    exact ⟨(same _ (by omega)).trans value,ih rest⟩

private theorem offsets_unchanged {m u : Mem} {rows : List Shard}
    (same : ∀ a, Hop3ProdRam.pinnedOff ≤ a → u a = m a)
    (stored : Offsets m base cursor rows) : Offsets u base cursor rows := by
  induction rows generalizing base cursor with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨first,rest⟩ := stored
    exact ⟨rows_unchanged same first,ih rest⟩

/-- Application-level operations outside the pinned region preserve the table. -/
theorem keep_stored {m u : Mem} {pins : Batch}
    (same : ∀ a, Hop3ProdRam.pinnedOff ≤ a → u a = m a)
    (stored : Stored m pins) : Stored u pins := by
  refine ⟨stored.cap,?_,offsets_unchanged same stored.offsets⟩
  intro j hj
  rw [same _ (by unfold Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals; omega),stored.cells j hj]

private theorem exec_call (rom : Checked prog) :
    exec prog pubIo tape 7474 slicePc (fun s => s.mem (t 1) = cell count)
      (fun s u => u.r3 = Goldilocks.ofNat 7482 ∧
        u.mem = memWrite (memWrite s.mem Ram.ARG0 (cell Hop3ProdRam.pinnedVals)) Ram.ARG1 (cell count)) := by
  obtain ⟨init,ops⟩ := codeAt_split rom.observe (n := 2) rfl
  intro f s hp num run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) init f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_moviNat Hop3ProdRam.pinnedVals (codeAt_head ops) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ := exec_ext5FromR0 (ops 1 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,⟨m4,z4⟩,r4⟩ :=
    ReadState.put_zero (a := Ram.ARG0) (by decide) (ops 2 (by decide)) f3 s3 p3
      (by rw [e3,e2,e1]; rfl) r3
  obtain ⟨f5,s5,hf5,hs5,p5,⟨m5,z5,val,_⟩,r5⟩ :=
    ReadState.get_zero (a := t 1) (by decide) (ops 3 (by decide)) f4 s4 p4 z4 r4
  obtain ⟨f6,s6,hf6,hs6,p6,⟨m6,_⟩,r6⟩ :=
    ReadState.put_zero (a := Ram.ARG1) (by decide) (ops 4 (by decide)) f5 s5 p5 z5 r5
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jal (target := slicePc) (by decide) (ops 5 (by decide)) f6 s6 p6 trivial r6
  have first : s4.mem = memWrite s.mem Ram.ARG0 (cell Hop3ProdRam.pinnedVals) := by
    rw [m4,e3,e2,e1]; rfl
  rw [first,memWrite_ne (by decide),num] at val
  exact ⟨g,u,by omega,by omega,pu,⟨by rw [eu],by rw [eu,m6,m5,first,val]⟩,ru⟩

private theorem read_pins (rom : Checked prog) :
    exec prog pubIo tape 7270 slicePc (fun s => Inputs s.mem sys pre)
      (fun s u => ∃ pins : Batch, pinsOk sys pre pins = true ∧ Stored u.mem pins ∧
        u.r3 = Goldilocks.ofNat 7482 ∧ u.mem Ram.ARG0 = cell Hop3ProdRam.pinnedVals ∧
        u.mem Ram.ARG1 = cell (flat pins).size ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s hp data run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_clear (by decide) rom.init f s hp trivial run
  have app : MemAgreeOn (region 0 0) s.mem u.mem := by
    intro a ha
    rw [mu,memWrite_ne (temp ha (by decide)),memWrite_ne (temp ha (by decide))]
  obtain ⟨k,v,hk,hv,pv,⟨shards,len,valid,cap,cur,vals,offsets,keep⟩,rv⟩ :=
    exec_shards (sys := sys) (shard := 0) (cursor := 0) rom pre.headers.size (Nat.zero_add _)
      (by decide) g u pu ⟨inputs_keep data app,by rw [mu,memWrite_ne (by decide),memWrite_same],
       by rw [mu,memWrite_same]⟩ ru
  rw [Nat.zero_add] at cap cur
  let pins := shards.toArray
  have shape : pinsOk sys pre pins = true := by
    unfold Valid at valid
    simp only [pins,pinsOk,Bool.and_eq_true,beq_iff_eq,List.size_toArray,len,true_and]
    simpa only [List.drop_zero] using valid
  have size : (flat pins).size = (values shards).length := by
    simp only [flat,pins,List.size_toArray]
  have stored : Stored v.mem pins := by
    refine ⟨by rw [size]; exact cap,?_,?_⟩
    · intro j hj
      rw [size] at hj
      have read := vals j hj
      rw [Nat.add_zero] at read
      simpa only [flat,pins,List.toList_toArray,List.getElem_toArray] using read
    · exact offsets
  obtain ⟨l,w,hl,hw,pw,⟨ra,mw⟩,rw'⟩ := exec_call (count := (flat pins).size)
    rom k v pv (by dsimp only; rw [size,cur]) rv
  refine ⟨l,w,by omega,by omega,pw,⟨pins,shape,keep_stored ?_ stored,ra,
    by rw [mw,memWrite_ne (by decide),memWrite_same],by rw [mw,memWrite_same],?_⟩,rw'⟩
  · intro a ha
    unfold Hop3ProdRam.pinnedOff at ha
    rw [mw,memWrite_ne (by unfold Ram.ARG1; omega),memWrite_ne (by unfold Ram.ARG0; omega)]
  · intro a ha
    rw [mw,memWrite_ne ha.2.2.1,memWrite_ne ha.2.1,keep _ ha,app _ ha]

end Pins

open Pins

/-- Execute the production reader and reach the call to observe the
complete pinned message. The postcondition makes no assumption about
the subsequent bulk-observation implementation. -/
theorem ProductionRom.decode_pinned (ok : ProductionRom.checkPinned prog = true) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7270 Pins.slicePc
      (fun s => Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre)
      (fun s u => ∃ pins : Pins.Batch, pinsOk sys pre pins = true ∧ Pins.Stored u.mem pins ∧
        u.r3 = Goldilocks.ofNat 7482 ∧ u.mem Ram.ARG0 = cell Hop3ProdRam.pinnedVals ∧
        u.mem Ram.ARG1 = cell (Pins.flat pins).size ∧ MemAgreeOn Pins.frame s.mem u.mem) := by
  intro f s hp ⟨p1,p2⟩ run
  exact read_pins (sys := sys) (pre := pre) (Pins.checked ok) f s hp (inputs p1 p2) run

namespace Pins

/-- Actual batch admission enforces a nonempty first shard, a nonempty
active set and at least one main column for every circuit. -/
theorem nonempty {m : Mem} {pins : Batch} (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (shape : pinsOk sys pre pins = true) :
    0 < (flat pins).size := by
  have hs : 0 < pre.headers.size := p2.shards_pos
  simp only [pinsOk,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at shape
  have hp : 0 < pins.size := by rw [shape.1]; exact hs
  have pair : (pre.headers[0],pins[0]) ∈ pre.headers.toList.zip pins.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨0,by simp [hs,hp],by simp⟩
  have first := shape.2 _ pair
  simp only [shardPinsOk,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at first
  obtain ⟨active,_,_,_,_,_⟩ := p2.shards_ok 0 hs
  let ids := Cryptix.CertiFRI.Stark.activeIndices pre.headers[0].active
  have ne : 0 < ids.length := active.2.1
  have row : 0 < pins[0].size := first.1.symm ▸ ne
  have listed : (ids[0],0) ∈ ids.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem ne)
  have width := first.2 _ listed
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem row,Option.getD_some] at width
  have valid : ids[0] < sys.circuits.size := by
    rw [← active.1]
    have mem := List.getElem_mem ne
    exact List.mem_range.mp (List.mem_filter.mp mem).1
  have main : 1 ≤ (sys.circuits[ids[0]]).mainWidth := (p1.circuits_ok _ valid).mainW_pos
  have pos : 0 < pins[0][0].size := by
    rw [width,pinnedWidth,show sys.circuits.getD ids[0] default = sys.circuits[ids[0]] by
        simp [Array.getD,valid]]
    omega
  have present : pins[0][0][0] ∈ values pins.toList := by
    apply List.mem_flatMap.mpr
    refine ⟨pins[0],by simp,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨pins[0][0],by simp,by simp⟩
  rw [flat,List.size_toArray]
  exact List.length_pos_of_mem present

/-- Application frame from the beginning of the Z₀ call to the first
extension-slice observation. This includes the entire public digest
area and the decoded message and claim tables. -/
def firstFrame (a : Nat) :=
  (StdRam.APP_BASE ≤ a ∨ a = 42) ∧ a < Hop3ProdRam.pinnedOff ∧ a ≠ Hop3ProdRam.z0 ∧
    ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase+8)

theorem firstFrame.ext {a sp : Nat} (ha : firstFrame a) : Sample.extFrame sp a :=
  ha.1.elim Or.inr fun h => .inl ⟨by rw [h]; decide, .inr h⟩

private theorem pins_app {a : Nat} (ha : firstFrame a) : frame a := by
  unfold firstFrame StdRam.APP_BASE Hop3ProdRam.pinnedOff at ha
  unfold frame region t Hop3ProdRam.t StdRam.S0 Ram.ARG0 Ram.ARG1
    Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals
  omega

private theorem sample_inputs {m u : Mem} {sp : Nat}
    (app : MemAgreeOn (Sample.firstFrame sp) m u) (data : Inputs m sys pre) :
    Inputs u sys pre := by
  have stable (a : Nat) (ha : StdRam.APP_BASE ≤ a) (ne : a ≠ Hop3ProdRam.z0) :=
    app a ⟨.inr ha,ne⟩
  have table (a : Nat) (ha : Hop3ProdRam.circMeta ≤ a) : u a = m a := by
    unfold Hop3ProdRam.circMeta at ha
    exact stable _ (by unfold StdRam.APP_BASE; omega) (by unfold Hop3ProdRam.z0; omega)
  refine ⟨data.shard_limit,data.circuit_limit,
    (stable _ (by decide) (by decide)).trans data.shards,
    (stable _ (by decide) (by decide)).trans data.circuits,?_,?_⟩
  · intro j hj
    obtain ⟨len,flags⟩ := data.flags j hj
    exact ⟨len,fun k hk => (table _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.hdrActive; omega)).trans
      (flags k hk)⟩
  · intro j hj
    obtain ⟨fixed,main,m,n,sz,fp,mp⟩ := data.widths j hj
    exact ⟨fixed,main,m,n,sz,(table _ (by unfold cm; omega)).trans fp,
      (table _ (by unfold cm; omega)).trans mp⟩

theorem keep_digest {m u : Mem} {d : Digest64} (app : MemAgreeOn firstFrame m u)
    (valid : StdRam.APP_BASE ≤ base) (limit : base+16 ≤ Hop3ProdRam.prepCommit)
    (digest : DigestLimbsAt m base d) : DigestLimbsAt u base d := by
  have inside (j : Nat) (lim : j < 16) : firstFrame (base+j) := by
    unfold Hop3ProdRam.prepCommit at limit
    unfold firstFrame Hop3ProdRam.pinnedOff Hop3ProdRam.z0 Hop3ProdRam.tBase
    omega
  intro j hj
  rw [app _ (inside _ (by omega)),Nat.add_assoc,app _ (inside _ (by omega)),← Nat.add_assoc]
  exact digest j hj

end Pins

namespace Pins

/-- Complete state when the reader has called the shared observation
routine. The live Z₀ output buffer, handle counter and stack are retained. -/
structure AtSlice (tape : VmTape) (m : Mem) (u : VmState)
    (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (d : Digest64) (next : V7Challenger) (z0 : GoldilocksExt5) (sp : Nat) (pins : Batch) : Prop where
  valid : pinsOk sys pre pins = true
  stored : Stored u.mem pins
  positive : 0 < (flat pins).size
  returnAddr : u.r3 = Goldilocks.ofNat 7482
  arg0 : u.mem Ram.ARG0 = cell Hop3ProdRam.pinnedVals
  arg1 : u.mem Ram.ARG1 = cell (flat pins).size
  stack : u.mem Ram.SP = cell sp
  challenge : u.mem Hop3ProdRam.z0 = z0
  live : Sample.BatchWord tape sys pre d u.mem next
  afterDraw : Sample.AfterDraw tape u.mem next
  counter : next.squeezeCtr.toNat ≤ 320
  handles : (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (m Ram.B2_NEXT_H).c0.toNat+16640
  keep : MemAgreeOn firstFrame m u.mem

end Pins

variable {sp : Nat} {d : Digest64} {next : V7Challenger} {z0 : GoldilocksExt5}

/-- Successful branch from the first sample to the real bulk observer.
The witness table and the sampled extension belong to one execution. -/
theorem ProductionRom.first_pinned_success (ok : ProductionRom.checkPinned prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (sample : (Sample.beforeSample sys pre d).inner.sampleExt5Aux 64 = (next,some z0)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7263 Pins.slicePc
      (fun s => Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre ∧
        s.mem Ram.SP = cell sp ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Sample.beforeSample sys pre d).inner.pending.data.toList ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+16640)+8 < Goldilocks.order)
      (fun s u => ∃ pins, Pins.AtSlice tape s.mem u sys pre d next z0 sp pins) := by
  intro f s hp ⟨p1,p2,stack,state,budget⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨sv,value,live,count,cost,app⟩,rv⟩ :=
    ProductionRom.sample_first (Bool.and_eq_true_iff.mp ok).1 lo hi sample f s hp
      ⟨stack,state,budget⟩ run
  obtain ⟨k,u,hk,hu,pu,⟨pins,shape,stored,ra,a0,a1,keep⟩,ru⟩ :=
    read_pins (sys := sys) (pre := pre) (Pins.checked ok) g v pv (sample_inputs app (inputs p1 p2)) rv
  refine ⟨k,u,hk.trans hg,hv.trans hu,pu,⟨pins,shape,stored,nonempty p1 p2 shape,ra,a0,a1,
    (keep _ (low (by decide))).trans sv,?_,?_,preserve_draw keep (live.sampled sample),
    count,?_,?_⟩,ru⟩
  · rw [keep _ (by unfold Pins.frame region; decide),value]
  · exact Sample.batchWord_stable live (fun a ha => keep _ (low (by omega)))
  · rw [keep _ (low (by decide))]
    exact cost
  · intro a ha
    rw [keep _ (pins_app ha),app _ ⟨ha.ext,ha.2.2.1⟩]

/-- The batch verifier either records failure of the bounded first draw
or reaches the extension observer with the exact typed pinned payload. -/
theorem ProductionRom.first_pinned (ok : ProductionRom.checkPinned prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42) :
    let c := Sample.beforeSample sys pre d
    ((c.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt c).2.ok = false) ∨
    ∃ next z0, c.inner.sampleExt5Aux 64 = (next,some z0) ∧
      v7BatchChallenger.sampleExt c = (z0,⟨next,true⟩) ∧
      ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7263 Pins.slicePc
        (fun s => Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre ∧
          s.mem Ram.SP = cell sp ∧ Hop3Phase3Absorbing tape s.mem sys.fri c.inner.pending.data.toList ∧
          8*((s.mem Ram.B2_NEXT_H).c0.toNat+16640)+8 < Goldilocks.order)
        (fun s u => ∃ pins, Pins.AtSlice tape s.mem u sys pre d next z0 sp pins) := by
  rcases Sample.first_ext_cases sys pre d with ⟨after,x,success,installed⟩ | failure
  · exact .inr ⟨after,x,success,installed,ProductionRom.first_pinned_success
      (sys := sys) (pre := pre) (d := d) (vkMeta := vkMeta) ok lo hi success⟩
  · exact .inl failure

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pins.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.flat_message' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pins.flat_message

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.preserve_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pins.preserve_draw

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.keep_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pins.keep_stored

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_pinned

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pins.nonempty

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.keep_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pins.keep_digest

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_pinned_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.first_pinned_success

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.first_pinned

end Cryptix.CertiWHIR.Exec.Hop3Rom

import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Widths

/-! # Hop 3 Phase 1 lookup chunks

The group loop at PC 3034 processes at most eight rows at a time. Its
first pass visits every argument, retaining the maximum argument degree
for each row. Its second pass uses these saved values when checking each
multiplicity contribution. The outer loop advances only after both passes.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open Entry (pcs)
open Zeros (protectedRam)
open private Initialize.exec_set Initialize.exec_copy Initialize.exec_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Nodes.copy Nodes.set Nodes.Table.degrees from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Messages.advance Messages.exec_advance Messages.test Messages.exec_test
  Messages.sumTo Messages.exec_sum from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Zeros.read Zeros.exec_read Zeros.scratch Zeros.reg Zeros.metadata Zeros.apart
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Zeros
open private Lookups.ValidRow Lookups.ArgCells Lookups.triple
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Lookups
open private Widths.sub_nat from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Widths
open private Entry.checked Entry.Checked from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {pc ci i nodeCur count start stop group len off : Nat}

namespace Chunks

abbrev t := Hop3ProdRam.t
abbrev Mem := Nat → GoldilocksExt5
abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev cm (ci field : Nat) := Hop3ProdRam.circMeta+16*ci+field
abbrev exec (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) :=
  ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape

def less (a b : Nat) := Nodes.copy a Ram.ARG0 ++ (Nodes.copy b Ram.ARG1 ++
  ([insJal pcs.u32LtBoolPc] ++ emitLoadAbs Ram.RET0))

def maximum (a b dst : Nat) :=
  less a b ++ (emitBeqImm 0 dst ++ Nodes.copy b a)

def checkDeg (a : Nat) := emitAssertLtImm pcs.assertU32LtPc a 1024

def difference (dst : Nat) := emitLoadAbs (t 12) ++ ([insMovFromR0 2] ++
  (emitLoadAbs (t 18) ++ ([insSubR 2] ++ emitStoreR0Abs dst)))

def header := Nodes.set 1 (t 15) ++ Nodes.set 0 (t 12)

def groupGuard := Zeros.read CmOff.LKP_LEN ++ (emitStoreR0Abs StdRam.S0 ++
  (less (t 12) StdRam.S0 ++ emitBeqImm 0 3510))

def endCode := Zeros.read CmOff.LKP_GSIZE ++ ([insMovFromR0 2] ++
  (emitLoadAbs (t 12) ++ ([insAddR 2] ++ (emitStoreR0Abs (t 16) ++
    (emitStoreR0Abs Ram.ARG0 ++ (Nodes.copy StdRam.S0 Ram.ARG1 ++
      ([insJal pcs.u32LtBoolPc] ++ (emitLoadAbs Ram.RET0 ++ (emitBneImmSkip 0 3115 3107 ++
        Nodes.copy StdRam.S0 (t 16))))))))))

def firstInit := Nodes.set 0 (t 17) ++ Nodes.copy (t 12) (t 18)

def row (limb : Nat) := Zeros.read CmOff.LKP_OFF ++ ([insMovFromR0 2] ++
  (emitLoadAbs (t 18) ++ [insAddR 2,insAddi Hop3ProdRam.lkpMeta,insMovFromR0 1,
    insLoadMem 0,insExt5GetLimb limb]))

def degree (dst : Nat) := [insMovFromR0 2] ++ (emitLoadAbs (t 1) ++
  ([insAddR 2,insAddi Hop3ProdRam.nodeMeta,insMovFromR0 1,insLoadMem 0,insExt5GetLimb 4] ++
    emitStoreR0Abs dst))

def firstRow := row 2 ++ ([insMovFromR0 2,insExt5GetLimb 1] ++ (emitStoreR0Abs StdRam.S2 ++
  ([insMovToR0 2] ++ (emitStoreR0Abs StdRam.S3 ++ Nodes.set 0 (t 19)))))

def argument := (emitLoadAbs StdRam.S3 ++ emitBeqImm 0 3246) ++
  (([insSubi 1] ++ emitStoreR0Abs StdRam.S3) ++
    (emitLoadIdx Hop3ProdRam.lkpArgs StdRam.S2 ++ (degree StdRam.S4 ++
      (maximum (t 19) StdRam.S4 3236 ++ Messages.advance StdRam.S2 3171))))

def firstCommit := difference StdRam.S2 ++
  (emitStoreR0IdxFrom Hop3ProdRam.friRow StdRam.S2 (t 19) ++
    (Messages.sumTo (t 19) (t 17) (t 17) ++
      (checkDeg (t 17) ++ Messages.advance (t 18) 3129)))

def secondInit := (emitLoadAbs (t 17) ++ ([insAddi 1] ++ emitStoreR0Abs StdRam.S2)) ++
  (checkDeg StdRam.S2 ++ (maximum (t 15) StdRam.S2 3365 ++ Nodes.copy (t 12) (t 18)))

def candidate := emitLoadIdx Hop3ProdRam.friRow StdRam.S3 ++ ([insMovFromR0 2] ++
  (emitLoadAbs (t 17) ++ ([insSubR 2,insMovFromR0 2] ++
    (emitLoadAbs StdRam.S2 ++ ([insAddR 2] ++ emitStoreR0Abs StdRam.S4)))))

def secondRow := row 0 ++ (degree StdRam.S2 ++ (difference StdRam.S3 ++
  (candidate ++ (checkDeg StdRam.S4 ++ (maximum (t 15) StdRam.S4 3491 ++
    Messages.advance (t 18) 3373)))))

def advance := Nodes.copy (t 16) (t 12) ++ [insJmp 3034]

def finalMax := less (t 13) (t 15) ++ (emitBeqImm 0 3543 ++
  ((Nodes.copy (t 15) StdRam.S0 ++ [insJmp 3551]) ++ Nodes.copy (t 13) StdRam.S0))

def finalGuard := Zeros.read CmOff.MAX_DEG ++
  ([insMovFromR0 2] ++ (emitLoadAbs StdRam.S0 ++ [insBne 2 pcs.failPc]))

def advanceCircuit := Zeros.read CmOff.NODE_LEN ++ ([insMovFromR0 2] ++
  (emitLoadAbs (t 1) ++ ([insAddR 2] ++ (emitStoreR0Abs (t 1) ++ Messages.advance (t 0) 1227))))

def main := header ++ (groupGuard ++ (endCode ++ (
  firstInit ++ (Messages.test (t 16) (t 18) 3309 ++ (firstRow ++ (
  argument ++ (firstCommit ++ (secondInit ++ (
  Messages.test (t 16) (t 18) 3501 ++ (secondRow ++ (advance ++ (
  finalMax ++ (finalGuard ++ (advanceCircuit))))))))))))))

theorem main_length : main.length = 566 := by rfl

end Chunks

def ProductionRom.checkChunks (prog : Array VmInstr) : Bool :=
  ProductionRom.checkWidths prog && checkAt prog 3022 Chunks.main

namespace Chunks

structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3Phase1ParseSubsCode prog pcs
  headerAt : CodeAt prog 3022 header
  groupGuardAt : CodeAt prog 3034 groupGuard
  endCodeAt : CodeAt prog 3069 endCode
  firstInitAt : CodeAt prog 3115 firstInit
  guard1 : CodeAt prog 3129 (Messages.test (t 16) (t 18) 3309)
  firstRowAt : CodeAt prog 3137 firstRow
  argumentAt : CodeAt prog 3171 argument
  firstCommitAt : CodeAt prog 3246 firstCommit
  secondInitAt : CodeAt prog 3309 secondInit
  guard2 : CodeAt prog 3373 (Messages.test (t 16) (t 18) 3501)
  secondRowAt : CodeAt prog 3381 secondRow
  advanceAt : CodeAt prog 3501 advance
  finalMaxAt : CodeAt prog 3510 finalMax
  finalGuardAt : CodeAt prog 3551 finalGuard
  advanceCircuitAt : CodeAt prog 3562 advanceCircuit

theorem checked (ok : ProductionRom.checkChunks prog = true) : Checked prog := by
  simp only [ProductionRom.checkChunks,ProductionRom.checkWidths,ProductionRom.checkLookups,
    ProductionRom.checkZeros,ProductionRom.checkNodes,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨entry,_⟩,_⟩,_⟩,_⟩,code⟩ := ok
  obtain ⟨sub,_,_,_,_,_⟩ := Entry.checked entry
  obtain ⟨a0,c1⟩ := codeAt_split (checkAt_iff.mp code) (n := 12) rfl
  obtain ⟨a1,c2⟩ := codeAt_split c1 (n := 35) rfl
  obtain ⟨a2,c3⟩ := codeAt_split c2 (n := 46) rfl
  obtain ⟨a3,c4⟩ := codeAt_split c3 (n := 14) rfl
  obtain ⟨a4,c5⟩ := codeAt_split c4 (n := 8) rfl
  obtain ⟨a5,c6⟩ := codeAt_split c5 (n := 34) rfl
  obtain ⟨a6,c7⟩ := codeAt_split c6 (n := 75) rfl
  obtain ⟨a7,c8⟩ := codeAt_split c7 (n := 63) rfl
  obtain ⟨a8,c9⟩ := codeAt_split c8 (n := 64) rfl
  obtain ⟨a9,c10⟩ := codeAt_split c9 (n := 8) rfl
  obtain ⟨a10,c11⟩ := codeAt_split c10 (n := 120) rfl
  obtain ⟨a11,c12⟩ := codeAt_split c11 (n := 9) rfl
  obtain ⟨a12,c13⟩ := codeAt_split c12 (n := 41) rfl
  obtain ⟨a13,a14⟩ := codeAt_split c13 (n := 11) rfl
  exact ⟨sub,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩

end Chunks

namespace Chunks

/-- Cells preserved by both chunk passes, including the zero-list degree
in temporary 13 and the stage-two width in temporary 14. -/
def frame (a : Nat) :=
  protectedRam a ∧ a ≠ t 12 ∧ ¬ (t 15 ≤ a ∧ a ≤ t 19) ∧
    ¬ (Hop3ProdRam.friRow ≤ a ∧ a < Hop3ProdRam.friRow+8)

def argCells (m : Mem) (arg count n : Nat) :=
  ∀ k < n, ∃ j < count, m (Hop3ProdRam.lkpArgs+arg+k) = cell j

/-- Live node and lookup tables consumed while computing the lookup bound. -/
structure View (m : Mem) (ci nodeCur count off len group : Nat) : Prop where
  small : ci < Hop3ProdRam.maxCirc
  span : nodeCur+count ≤ Hop3ProdRam.maxNodes
  rows : off+len ≤ Hop3ProdRam.maxLookups
  pos : 1 ≤ group
  limit : group ≤ 8
  index : m (t 0) = cell ci
  node : m (t 1) = cell nodeCur
  size : m (cm ci CmOff.LKP_LEN) = cell len
  offset : m (cm ci CmOff.LKP_OFF) = cell off
  groups : m (cm ci CmOff.LKP_GSIZE) = cell group
  degrees : Nodes.Degrees m nodeCur count
  lookup : ∀ j < len, ∃ mult < count, ∃ arg n, arg+n ≤ Hop3ProdRam.maxLkpArgs ∧
    m (Hop3ProdRam.lkpMeta+off+j) = Lookups.triple mult arg n ∧ argCells m arg count n

theorem view_of_tables {m : Mem} {n first last pref : Nat} {xs : Array (Node Goldilocks)}
    {ls : Array Lookup}
    (small : ci < Hop3ProdRam.maxCirc) (span : nodeCur+xs.size ≤ Hop3ProdRam.maxNodes)
    (bound : pref ≤ xs.size) (pos : 1 ≤ group) (lim : group ≤ 8)
    (idx : m (t 0) = cell ci) (node : m (t 1) = cell nodeCur)
    (gs : m (cm ci CmOff.LKP_GSIZE) = cell group) (nodes : Nodes.Table m nodeCur n xs)
    (table : Lookups.Done m ci off first last pref ls) :
    View m ci nodeCur xs.size off ls.size group := by
  refine ⟨small,span,table.span,pos,lim,idx,node,table.length,table.offset,gs,Nodes.Table.degrees nodes,?_⟩
  intro j hj
  obtain ⟨arg,_,room,mult,row,cells⟩ := table.cells j hj
  rw [← Nat.add_assoc] at row
  refine ⟨ls[j].multiplicity,mult.trans_le bound,arg,ls[j].args.size,room.trans table.args_le,row,?_⟩
  intro k hk
  obtain ⟨lt,read⟩ := cells k hk
  exact ⟨_,lt.trans_le bound,read⟩

def viewFrame (a : Nat) := a = t 0 ∨ a = t 1 ∨ Hop3ProdRam.circMeta ≤ a

theorem view_keep {m m' : Mem} (view : View m ci nodeCur count off len group)
    (app : MemAgreeOn viewFrame m m') : View m' ci nodeCur count off len group := by
  have high (a : Nat) (ha : Hop3ProdRam.circMeta ≤ a) : m' a = m a := by
    exact app _ (.inr (.inr ha))
  have metaOk (k : Nat) := high (cm ci k) (by unfold cm; omega)
  refine ⟨view.small,view.span,view.rows,view.pos,view.limit,
    (app _ (by unfold viewFrame; decide)).trans view.index,
    (app _ (by unfold viewFrame; decide)).trans view.node,
    (metaOk _).trans view.size,(metaOk _).trans view.offset,(metaOk _).trans view.groups,?_,?_⟩
  · intro a ha
    rw [high _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta; omega)]
    exact view.degrees _ ha
  · intro j hj
    obtain ⟨v,lt,arg,n,room,row,cells⟩ := view.lookup _ hj
    refine ⟨v,lt,arg,n,room,?_,?_⟩
    · rw [high _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpMeta; omega),row]
    · intro k hk
      rw [high _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpArgs; omega)]
      exact cells k hk

def persistent (q : Nat) := protectedRam q ∨ StdRam.S0 ≤ q ∧ q ≤ StdRam.S4

theorem away {q : Nat} (hq : persistent q) : q ≠ Ram.ARG0 ∧ q ≠ Ram.ARG1 ∧ q ≠ Ram.RET0 := by
  unfold persistent protectedRam Ram.SP Ram.B2_NEXT_H Ram.CONST_ONE StdRam.APP_BASE StdRam.S0 StdRam.S4 at hq
  unfold Ram.ARG0 Ram.ARG1 Ram.RET0
  omega

abbrev tmp (k : Nat) : persistent (t k) := .inl (Zeros.reg _)

variable {a b x y : Nat}

theorem exec_less (rom : Checked prog) (ord : pc+17 < Goldilocks.order)
    (aOrd : a < Goldilocks.order) (bOrd : b < Goldilocks.order) (src : persistent b)
    (small : x < 1024) (small' : y < 1024)
    (code : CodeAt prog pc (less a b)) :
    exec prog pubIo tape pc (pc+20)
      (fun s => s.mem a = cell x ∧ s.mem b = cell y)
      (fun s u => u.r0 = Goldilocks.ofNat (if x < y then 1 else 0) ∧
        MemAgreeOn persistent s.mem u.mem) := by
  obtain ⟨first,c1⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨second,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨jal,load⟩ := codeAt_split c2 (n := 1) rfl
  intro f s hp ⟨prev,deg⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Initialize.exec_copy aOrd (by decide) first f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ :=
    Initialize.exec_copy bOrd (by decide) second g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_jal (target := pcs.u32LtBoolPc) (by decide) (codeAt_head jal) j v pv trivial rv
  have mw : w.mem = v.mem := by rw [ew]
  have left : (w.mem Ram.ARG0).c0.toNat = x := by
    rw [mw,mv,memWrite_ne (by decide),mu,memWrite_same,prev]
    exact gl_toNat_ofNat_of_lt (small.trans (by decide))
  have right : (w.mem Ram.ARG1).c0.toNat = y := by
    rw [mw,mv,memWrite_same,mu,memWrite_ne (away src).1,deg]
    exact gl_toNat_ofNat_of_lt (small'.trans (by decide))
  obtain ⟨l,z,hl,hz,pz,⟨mz,_⟩,rz⟩ :=
    exec_subH3U32LtBool ord (by decide) rom.sub.cU32LtBool k w pw
      ⟨by rw [ew],by rw [left]; omega,by rw [right]; omega⟩ rw'
  rw [left,right] at mz
  obtain ⟨r,q,hr,hq,pq,eq,rq⟩ := exec_emitLoadAbs (by decide) load l z pz trivial rz
  refine ⟨r,q,by omega,by omega,pq,⟨by rw [eq,mz,memWrite_same]; rfl,?_⟩,rq⟩
  intro a ha
  obtain ⟨a0,a1,ret⟩ := away ha
  have mq : q.mem = z.mem := by rw [eq]
  rw [mq,mz,memWrite_ne ret,mw,mv,memWrite_ne a1,mu,memWrite_ne a0]

theorem exec_max (rom : Checked prog) (ord : pc+32 < Goldilocks.order)
    (aOrd : a < Goldilocks.order) (bOrd : b < Goldilocks.order)
    (src : persistent b) (dst : persistent a)
    (small : x < 1024) (small' : y < 1024)
    (code : CodeAt prog pc (maximum a b (pc+32))) :
    exec prog pubIo tape pc (pc+32)
      (fun s => s.mem a = cell x ∧ s.mem b = cell y)
      (fun s u => u.mem a = cell (max x y) ∧
        MemAgreeOn (fun q => persistent q ∧ q ≠ a) s.mem u.mem) := by
  obtain ⟨lt,c1⟩ := codeAt_split code (n := 20) rfl
  obtain ⟨test,save⟩ := codeAt_split c1 (n := 4) rfl
  intro f s hp ⟨first,last⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨val,app⟩,ru⟩ :=
    exec_less rom (by omega) aOrd bOrd src small small' lt f s hp ⟨first,last⟩ run
  obtain ⟨j,v,hj,hv,rv,jump⟩ := exec_emitBeqImm_split ord test pu ru
  rcases jump with ⟨eq,ev⟩|⟨ne,ev⟩
  · have le : y ≤ x := by
      by_contra! smaller
      rw [val,ite_eq_left smaller] at eq
      exact (by decide : Goldilocks.ofNat 1 ≠ Goldilocks.ofNat 0) eq
    have mv : v.mem = u.mem := by rw [ev]
    exact ⟨j,v,hj.trans hg,hu.trans hv,by rw [ev],
      ⟨by rw [mv,app _ dst,first,max_eq_left le],fun q hq => by rw [mv,app _ hq.1]⟩,rv⟩
  · have smaller : x < y := by
      by_contra bad
      exact ne (by rw [val,ite_eq_right bad])
    obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
      Initialize.exec_copy bOrd aOrd save j v (by rw [ev]) trivial rv
    have mv : v.mem = u.mem := by rw [ev]
    exact ⟨k,w,by omega,by omega,pw,
      ⟨by rw [mw,memWrite_same,mv,app _ src,last,max_eq_right smaller.le]; rfl,
       fun q hq => by rw [mw,memWrite_ne hq.2,mv,app _ hq.1]⟩,rw'⟩

end Chunks

namespace Chunks

variable {arg n peak j dst : Nat}

theorem exec_degree (addr : dst < Goldilocks.order)
    (span : nodeCur+count ≤ Hop3ProdRam.maxNodes) (idx : j < count)
    (code : CodeAt prog pc (degree dst)) :
    exec prog pubIo tape pc (pc+14)
      (fun s => s.r0 = Goldilocks.ofNat j ∧ s.mem (t 1) = cell nodeCur ∧ Nodes.Degrees s.mem nodeCur count)
      (fun s u => ∃ deg < 1024, u.mem = memWrite s.mem dst (cell deg) ∧
        deg = (s.mem (Hop3ProdRam.nodeMeta+nodeCur+j)).c4.toNat) := by
  obtain ⟨mov,c1⟩ := codeAt_split code (n := 1) rfl
  obtain ⟨ld,c2⟩ := codeAt_split c1 (n := 3) rfl
  obtain ⟨ops,put⟩ := codeAt_split c2 (n := 5) rfl
  intro f s hp ⟨index,cur,degrees⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ := exec_emitLoadAbs (by decide) ld f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_addR 2 (by decide) (codeAt_head ops) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_addi Hop3ProdRam.nodeMeta (ops 1 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_movFromR0 1 (by decide) (ops 2 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,⟨_,e6⟩,r6⟩ :=
    exec_loadMem (off := 0) (ops 3 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ :=
    exec_ext5GetLimb 4 (by decide) (ops 4 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitStoreR0Abs addr put f7 s7 p7 trivial r7
  have atNode : (s5.r1.add (Goldilocks.ofNat 0)).toNat = Hop3ProdRam.nodeMeta+nodeCur+j := by
    simp only [e5,e4,e3,e2,e1,VmState.setReg,VmState.getReg,cur,index,
      cell,GoldilocksExt5.embed,gl_add_ofNat_eq,Nat.add_zero]
    rw [gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxNodes at span
                                 unfold Hop3ProdRam.nodeMeta Goldilocks.order; omega)]
    omega
  rw [atNode] at e6
  have m5 : s5.mem = s.mem := by rw [e5,e4,e3,e2,e1]; rfl
  exact ⟨g,u,by omega,by omega,pu,
    ⟨_,degrees j idx,by rw [eu,e7,e6,m5,cell,gl_ofNat_toNat]; rfl,rfl⟩,ru⟩

private def argFrame (a : Nat) := protectedRam a ∧ a ≠ t 19

private theorem arg_live {a : Nat} (ha : viewFrame a) : argFrame a := by
  unfold viewFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta at ha
  unfold argFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
  omega

private theorem exec_argument_test (rom : Checked prog) (small : n ≤ Hop3ProdRam.maxLkpArgs) :
    exec prog pubIo tape 3171 (if n = 0 then 3246 else 3178)
      (fun s => s.mem StdRam.S3 = cell n)
      (fun s u => u.mem = s.mem ∧ u.r0 = Goldilocks.ofNat n) := by
  obtain ⟨ld,check⟩ := codeAt_split (codeAt_append_left rom.argumentAt) (n := 3) rfl
  intro f s hp read run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) ld f s hp trivial run
  have val : u.r0 = Goldilocks.ofNat n := by rw [eu,read]; rfl
  obtain ⟨k,w,hk,hw,rw',jump⟩ := exec_emitBeqImm_split (by decide) check pu ru
  rcases jump with ⟨eq,ew⟩|⟨ne,ew⟩
  · have done := gl_ofNat_inj_of_lt (small.trans_lt (by decide)) (by decide) (val.symm.trans eq)
    exact ⟨k,w,hk.trans hg,hu.trans hw,by rw [ite_eq_left done,ew],
      ⟨by rw [ew,eu],by rw [ew,done]⟩,rw'⟩
  · have more : n ≠ 0 := fun e => ne (by rw [val,e])
    exact ⟨k,w,hk.trans hg,hu.trans hw,by rw [ite_eq_right more,ew],
      ⟨by rw [ew,eu],by rw [ew]; exact val⟩,rw'⟩

private theorem exec_argument_read (rom : Checked prog) (bound : arg+(n+1) ≤ Hop3ProdRam.maxLkpArgs)
    (span : nodeCur+count ≤ Hop3ProdRam.maxNodes) (idx : j < count) :
    exec prog pubIo tape 3178 3204
      (fun s => s.r0 = Goldilocks.ofNat (n+1) ∧ s.mem StdRam.S2 = cell arg ∧
        s.mem (Hop3ProdRam.lkpArgs+arg) = cell j ∧ s.mem (t 1) = cell nodeCur ∧
        Nodes.Degrees s.mem nodeCur count)
      (fun s u => ∃ deg < 1024,
        u.mem = memWrite (memWrite s.mem StdRam.S3 (cell n)) StdRam.S4 (cell deg)) := by
  obtain ⟨dec,c1⟩ := codeAt_split (codeAt_append_right rom.argumentAt) (n := 6) rfl
  obtain ⟨sub,put⟩ := codeAt_split dec (n := 1) rfl
  obtain ⟨read,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨load,_⟩ := codeAt_split c2 (n := 14) rfl
  intro f s hp ⟨num,ptr,ref,node,degrees⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_subi 1 (codeAt_head sub) f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs (by decide) put g u pu trivial ru
  have ord : n+1 < Goldilocks.order :=
    Nat.lt_of_le_of_lt (by omega : n+1 ≤ Hop3ProdRam.maxLkpArgs) (by decide)
  have mv : v.mem = memWrite s.mem StdRam.S3 (cell n) := by
    rw [ev,eu,num,Widths.sub_nat ord (by omega),Nat.add_sub_cancel]
  have atArg : (v.mem StdRam.S2).c0.toNat + Hop3ProdRam.lkpArgs = Hop3ProdRam.lkpArgs+arg := by
    rw [mv,memWrite_ne (by decide),ptr]
    change (Goldilocks.ofNat arg).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxLkpArgs at bound; unfold Goldilocks.order; omega),
      Nat.add_comm]
  obtain ⟨l,w,hl,hw,pw,⟨_,_,val,mw,_⟩,rw'⟩ :=
    exec_emitLoadIdx (by decide) read k v pv (by
      dsimp only; rw [atArg]
      unfold Hop3ProdRam.maxLkpArgs at bound
      unfold Hop3ProdRam.lkpArgs Goldilocks.order; omega) rv
  rw [atArg,mv,memWrite_ne (by unfold Hop3ProdRam.lkpArgs StdRam.S3; omega),ref] at val
  rw [mv] at mw
  have keep : Nodes.Degrees w.mem nodeCur count := by
    intro a ha
    rw [mw,memWrite_ne (by unfold Hop3ProdRam.nodeMeta StdRam.S3; omega)]
    exact degrees a ha
  obtain ⟨r,z,hr,hz,pz,⟨deg,small,mz,_⟩,rz⟩ :=
    exec_degree (by decide) span idx load l w pw
      ⟨val,by rw [mw,memWrite_ne (by decide),node],keep⟩ rw'
  rw [mw] at mz
  exact ⟨r,z,by omega,by omega,pz,⟨deg,small,mz⟩,rz⟩

private theorem exec_argument_step (rom : Checked prog) (bound : arg+(n+1) ≤ Hop3ProdRam.maxLkpArgs)
    (span : nodeCur+count ≤ Hop3ProdRam.maxNodes) (idx : j < count) (small : peak < 1024) :
    exec prog pubIo tape 3178 3171
      (fun s => s.r0 = Goldilocks.ofNat (n+1) ∧ s.mem StdRam.S2 = cell arg ∧
        s.mem (Hop3ProdRam.lkpArgs+arg) = cell j ∧ s.mem (t 1) = cell nodeCur ∧
        Nodes.Degrees s.mem nodeCur count ∧ s.mem (t 19) = cell peak)
      (fun s u => ∃ peak' < 1024, u.mem StdRam.S2 = cell (arg+1) ∧
        u.mem StdRam.S3 = cell n ∧ u.mem (t 19) = cell peak' ∧ MemAgreeOn argFrame s.mem u.mem) := by
  have tail := codeAt_append_right (codeAt_append_right
    (codeAt_append_right (codeAt_append_right rom.argumentAt)))
  obtain ⟨update,inc⟩ := codeAt_split tail (n := 32) rfl
  intro f s hp ⟨value,ptr,ref,node,degrees,prev⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨deg,lim,mu⟩,ru⟩ :=
    exec_argument_read rom bound span idx f s hp ⟨value,ptr,ref,node,degrees⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨fresh,app⟩,rv⟩ :=
    exec_max (pc := 3204) rom (by decide) (by decide) (by decide) (.inr (by decide)) (tmp _)
      small lim update g u pu
      ⟨by rw [mu,memWrite_ne (by decide),memWrite_ne (by decide),prev],by rw [mu,memWrite_same]⟩ ru
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ := Messages.exec_advance (i := arg) (by decide) (by decide)
    inc k v pv (by dsimp only; rw [app _ ⟨.inr (by decide),by decide⟩,mu,
      memWrite_ne (by decide),memWrite_ne (by decide),ptr]) rv
  refine ⟨l,w,by omega,by omega,pw,⟨max peak deg,by omega,by rw [mw,memWrite_same],
    by rw [mw,memWrite_ne (by decide),app _ ⟨.inr (by decide),by decide⟩,mu,
      memWrite_ne (by decide),memWrite_same],by rw [mw,memWrite_ne (by decide),fresh],?_⟩,rw'⟩
  intro a ha
  have reg := ha.1
  unfold protectedRam Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP StdRam.APP_BASE at reg
  rw [mw,memWrite_ne (by unfold StdRam.S2; omega),app _ ⟨.inl ha.1,ha.2⟩,mu,
    memWrite_ne (by unfold StdRam.S4; omega),memWrite_ne (by unfold StdRam.S3; omega)]

end Chunks

namespace Chunks

variable {arg n peak j limb : Nat} {v : GoldilocksExt5}

private theorem exec_argument_loop (rom : Checked prog) (bound : arg+n ≤ Hop3ProdRam.maxLkpArgs)
    (span : nodeCur+count ≤ Hop3ProdRam.maxNodes) (small : peak < 1024) :
    exec prog pubIo tape 3171 3246
      (fun s => s.mem StdRam.S2 = cell arg ∧ s.mem StdRam.S3 = cell n ∧
        s.mem (t 1) = cell nodeCur ∧ Nodes.Degrees s.mem nodeCur count ∧
        s.mem (t 19) = cell peak ∧ argCells s.mem arg count n)
      (fun s u => ∃ peak' < 1024, u.mem (t 19) = cell peak' ∧ MemAgreeOn argFrame s.mem u.mem) := by
  induction n generalizing arg peak with
  | zero =>
    intro f s hp ⟨_,num,_,_,val,_⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
      exec_argument_test (n := 0) rom (by decide) f s hp num run
    exact ⟨g,u,hg,hu,pu,⟨peak,small,by rw [mu,val],by rw [mu]; exact memAgreeOn_refl⟩,ru⟩
  | succ n ih =>
    intro f s hp ⟨ptr,num,node,degs,val,refs⟩ run
    obtain ⟨idx,valid,head⟩ := refs 0 (by omega)
    obtain ⟨g,u,hg,hu,pu,⟨mu,reg⟩,ru⟩ :=
      exec_argument_test (n := n+1) rom (by omega) f s hp num run
    obtain ⟨k,w,hk,hw,pw,⟨peak',lim,s2,s3,v,app⟩,rw'⟩ :=
      exec_argument_step rom bound span valid small g u pu
        (by dsimp only; rw [mu]; exact ⟨reg,ptr,head,node,degs,val⟩) ru
    rw [mu] at app
    have kept (a : Nat) (ha : Hop3ProdRam.circMeta ≤ a) :=
      app a (arg_live (.inr (.inr ha)))
    have degrees : Nodes.Degrees w.mem nodeCur count := by
      intro a ha
      rw [kept _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta; omega)]
      exact degs a ha
    have args : argCells w.mem (arg+1) count n := by
      intro a ha
      rw [kept _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpArgs; omega),
        show Hop3ProdRam.lkpArgs+(arg+1)+a = Hop3ProdRam.lkpArgs+arg+(a+1) by omega]
      exact refs (a+1) (by omega)
    obtain ⟨l,x,hl,hx,px,⟨final,hi,stored,keep⟩,rx⟩ :=
      ih (arg := arg+1) (by omega) lim k w pw
        ⟨s2,s3,(app _ (arg_live (.inr (.inl rfl)))).trans node,degrees,v,args⟩ rw'
    exact ⟨l,x,by omega,by omega,px,⟨final,hi,stored,memAgreeOn_trans app keep⟩,rx⟩

private theorem exec_row (small : ci < Hop3ProdRam.maxCirc)
    (span : off+len ≤ Hop3ProdRam.maxLookups) (idx : j < len)
    (k : limb < 5) (code : CodeAt prog pc (row limb)) :
    exec prog pubIo tape pc (pc+15)
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci CmOff.LKP_OFF) = cell off ∧
        s.mem (t 18) = cell j ∧ s.mem (Hop3ProdRam.lkpMeta+off+j) = v)
      (fun s u => u.mem = s.mem ∧ u.e = v ∧ u.r0 = ext5GetLimb v limb) := by
  obtain ⟨get,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨load,ops⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp ⟨ciVal,offVal,index,stored⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,a1⟩,r1⟩ :=
    Zeros.exec_read (value := Goldilocks.ofNat off) small (by decide) get f s hp ⟨ciVal,offVal⟩ run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_emitLoadAbs (by decide) load f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_addR 2 (by decide) (codeAt_head ops) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_addi Hop3ProdRam.lkpMeta (ops 1 (by simp)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_movFromR0 1 (by decide) (ops 2 (by simp)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,⟨_,e7⟩,r7⟩ :=
    exec_loadMem (off := 0) (ops 3 (by simp)) f6 s6 p6 trivial r6
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_ext5GetLimb limb k (ops 4 (by simp)) f7 s7 p7 trivial r7
  have addr : (s6.r1.add (Goldilocks.ofNat 0)).toNat = Hop3ProdRam.lkpMeta+off+j := by
    simp only [e6,e5,e4,e3,e2,VmState.setReg,VmState.getReg,m1,a1,index,
      cell,GoldilocksExt5.embed,gl_add_ofNat_eq,Nat.add_zero]
    rw [gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxLookups at span
                                 unfold Hop3ProdRam.lkpMeta Goldilocks.order; omega)]
    omega
  rw [addr] at e7
  have m6 : s6.mem = s.mem := by rw [e6,e5,e4,e3,e2]; exact m1
  exact ⟨g,u,by omega,by omega,pu,by rw [eu,e7,m6,stored]; exact ⟨rfl,rfl,rfl⟩,ru⟩

private theorem exec_first_row {mult : Nat} (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (span : off+len ≤ Hop3ProdRam.maxLookups) (idx : j < len) :
    exec prog pubIo tape 3137 3171
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci CmOff.LKP_OFF) = cell off ∧
        s.mem (t 18) = cell j ∧ s.mem (Hop3ProdRam.lkpMeta+off+j) = Lookups.triple mult arg n)
      (fun s u => u.mem StdRam.S2 = cell arg ∧ u.mem StdRam.S3 = cell n ∧
        u.mem (t 19) = cell 0 ∧ MemAgreeOn argFrame s.mem u.mem) := by
  obtain ⟨load,c1⟩ := codeAt_split rom.firstRowAt (n := 15) rfl
  obtain ⟨move,c2⟩ := codeAt_split c1 (n := 2) rfl
  obtain ⟨s2,c3⟩ := codeAt_split c2 (n := 5) rfl
  obtain ⟨back,c4⟩ := codeAt_split c3 (n := 1) rfl
  obtain ⟨s3,zero⟩ := codeAt_split c4 (n := 5) rfl
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨mu,limbs,num⟩,ru⟩ :=
    exec_row (v := Lookups.triple mult arg n) small span idx (by decide) load f s hp input run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head move) g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_ext5GetLimb 1 (by decide) (move 1 (by decide)) k v pv trivial rv
  obtain ⟨b,x,hb,hx,px,ex,rx⟩ := exec_emitStoreR0Abs (by decide) s2 l w pw trivial rw'
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ :=
    exec_movToR0 2 (by decide) (codeAt_head back) b x px trivial rx
  obtain ⟨a,y,ha,hy,py,ey,ry⟩ := exec_emitStoreR0Abs (by decide) s3 r z pz trivial rz
  obtain ⟨o,q,ho,hq,pq,⟨mq,_⟩,rq⟩ :=
    Initialize.exec_set (a := t 19) (v := 0) (by decide) zero a y py trivial ry
  have my : y.mem = memWrite (memWrite s.mem StdRam.S2 (cell arg)) StdRam.S3 (cell n) := by
    rw [ey,ez,ex,ew,ev,num,limbs,mu]; rfl
  rw [my] at mq
  refine ⟨o,q,by omega,by omega,pq,
    ⟨by rw [mq,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same],
     by rw [mq,memWrite_ne (by decide),memWrite_same],by rw [mq,memWrite_same],?_⟩,rq⟩
  intro a ha
  have reg := ha.1
  unfold protectedRam Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP StdRam.APP_BASE at reg
  rw [mq,memWrite_ne ha.2,memWrite_ne (by unfold StdRam.S3; omega),memWrite_ne (by unfold StdRam.S2; omega)]

theorem exec_arguments (rom : Checked prog) (idx : j < len) :
    exec prog pubIo tape 3137 3246
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 18) = cell j)
      (fun s u => ∃ peak < 1024, u.mem (t 19) = cell peak ∧
        MemAgreeOn (fun a => protectedRam a ∧ a ≠ t 19) s.mem u.mem) := by
  intro f s hp ⟨input,index⟩ run
  obtain ⟨mult,_,arg,n,room,row,cells⟩ := input.lookup j idx
  obtain ⟨g,u,hg,hu,pu,⟨arg0,size,zero,app⟩,ru⟩ :=
    exec_first_row (mult := mult) (arg := arg) (n := n) rom input.small input.rows idx
      f s hp ⟨input.index,input.offset,index,row⟩ run
  have fresh := view_keep input (m' := u.mem) (fun a ha => app a (arg_live ha))
  have read : argCells u.mem arg count n := by
    intro a ha
    rw [app _ (arg_live (.inr (.inr (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpArgs; omega))))]
    exact cells a ha
  obtain ⟨k,w,hk,hw,pw,⟨peak,small,result,keep⟩,rw'⟩ :=
    exec_argument_loop (peak := 0) rom room input.span (by decide)
      g u pu ⟨arg0,size,fresh.node,fresh.degrees,zero,read⟩ ru
  exact ⟨k,w,hk.trans hg,hu.trans hw,pw,⟨peak,small,result,memAgreeOn_trans app keep⟩,rw'⟩

theorem exec_multiplicity (rom : Checked prog) (idx : j < len) :
    exec prog pubIo tape 3381 3410
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 18) = cell j)
      (fun s u => ∃ deg < 1024, u.mem = memWrite s.mem StdRam.S2 (cell deg)) := by
  obtain ⟨rd,c1⟩ := codeAt_split rom.secondRowAt (n := 15) rfl
  obtain ⟨get,_⟩ := codeAt_split c1 (n := 14) rfl
  intro f s hp ⟨input,index⟩ run
  obtain ⟨mult,bound,arg,n,_,row,_⟩ := input.lookup j idx
  obtain ⟨g,u,hg,hu,pu,⟨mu,_,val⟩,ru⟩ :=
    exec_row (v := Lookups.triple mult arg n) input.small input.rows idx (by decide) rd
      f s hp ⟨input.index,input.offset,index,row⟩ run
  obtain ⟨k,w,hk,hw,pw,⟨deg,small,mw,_⟩,rw'⟩ :=
    exec_degree (by decide) input.span bound get g u pu
      ⟨val,by rw [mu,input.node],by rw [mu]; exact input.degrees⟩ ru
  rw [mu] at mw
  exact ⟨k,w,hk.trans hg,hu.trans hw,pw,⟨deg,small,mw⟩,rw'⟩

end Chunks

namespace Chunks

variable {a j total : Nat}

theorem exec_difference (address : a < Goldilocks.order) (lo : start ≤ j)
    (hi : j ≤ Hop3ProdRam.maxLookups) (code : CodeAt prog pc (difference a)) :
    exec prog pubIo tape pc (pc+13)
      (fun s => s.mem (t 12) = cell start ∧ s.mem (t 18) = cell j)
      (fun s u => u.mem = memWrite s.mem a (cell (j-start))) := by
  obtain ⟨left,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨right,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨sub,save⟩ := codeAt_split c3 (n := 1) rfl
  intro f s hp ⟨base,idx⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) left f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) right k v pv trivial rv
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ :=
    exec_subR 2 (by decide) (codeAt_head sub) l w pw trivial rw'
  obtain ⟨o,q,ho,hq,pq,eq,rq⟩ := exec_emitStoreR0Abs address save r z pz trivial rz
  refine ⟨o,q,by omega,by omega,pq,?_,rq⟩
  simp only [eq,ez,ew,ev,eu,VmState.getReg,VmState.setReg,base,idx,cell,GoldilocksExt5.embed,
    Widths.sub_nat (hi.trans_lt (by decide)) lo]

theorem exec_check (rom : Checked prog) (ord : pc+15 < Goldilocks.order)
    (addr : a < Goldilocks.order) (small : total < Goldilocks.order)
    (code : CodeAt prog pc (checkDeg a)) :
    exec prog pubIo tape pc (pc+15)
      (fun s => s.mem a = cell total)
      (fun s u => total < 1024 ∧ MemAgreeOn persistent s.mem u.mem) := by
  intro f s hp val run
  obtain ⟨g,u,hg,hu,pu,⟨lt,keep⟩,ru⟩ :=
    exec_emitAssertLtImm rom.sub.failTrap rom.sub.assertOrd ord addr (by decide)
      rom.sub.cAssertU32Lt code f s hp trivial run
  rw [val] at lt
  change (Goldilocks.ofNat total).toNat < 1024 at lt
  rw [gl_toNat_ofNat_of_lt small] at lt
  exact ⟨g,u,hg,hu,pu,⟨lt,fun a ha => keep a ⟨(away ha).1,(away ha).2.1⟩⟩,ru⟩

theorem view_frame {a : Nat} (ha : viewFrame a) : frame a := by
  unfold viewFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta at ha
  unfold frame protectedRam StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friRow
  omega

end Chunks

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.view_of_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.view_of_tables

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.view_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.view_keep

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.away

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_less

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_max

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_degree

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_arguments

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_multiplicity

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_difference

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_check

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.view_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.view_frame

end Cryptix.CertiWHIR.Exec.Hop3Rom

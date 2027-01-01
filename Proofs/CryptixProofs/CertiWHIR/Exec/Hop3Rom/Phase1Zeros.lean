import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes

/-! # Hop 3 Phase 1 zero-constraint table

Read the zero-list metadata, check every node reference, update the saved
user degree, and advance the zero cursor. The end-of-loop cursor bound is
derived from the actual indexed stores before using the field inequality
as an ordinary bound on the number of stored references.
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
open private Initialize.exec_set Initialize.exec_copy Initialize.exec_inc Initialize.exec_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private ReadState.get_zero ReadState.put_zero
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState
open private Entry.checked Entry.Checked
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry
open private Nodes.scalar Nodes.copy Nodes.exec_scalar Nodes.degree Nodes.saveDegree
  Nodes.Table.degrees from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Messages.test Messages.sumTo Messages.exec_sum Messages.exec_test Messages.advance
  Messages.exec_advance from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc ci i nodeCur count cursor : Nat}

namespace Zeros

private abbrev t := Hop3ProdRam.t
private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev cm (ci off : Nat) := Hop3ProdRam.circMeta+16*ci+off
private abbrev size := hop3Cdhz25ProdConfig.memSize
private abbrev exec (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) :=
  ExecLeadsP prog pubIo size tape

private def place (off addr : Nat) := emitStoreCm Hop3ProdRam.circMeta (t 0) off addr
private def read (off : Nat) := emitLoadCm Hop3ProdRam.circMeta (t 0) off
private def init (addr : Nat) := [insMoviNat 0] ++ emitStoreR0Abs addr
private def inc (addr : Nat) := emitLoadAbs addr ++ ([insAddi 1] ++ emitStoreR0Abs addr)

private def header (slot off len cap : Nat) :=
  place off (t slot) ++ (Nodes.scalar (t 10) ++ (place len (t 10) ++
    (Messages.sumTo (t slot) (t 10) StdRam.S0 ++
     (emitAssertLeImm pcs.assertU32LtPc StdRam.S0 cap ++ init (t 12)))))

private def reference (slot field : Nat) :=
  Nodes.scalar (t slot) ++ (read field ++ (emitStoreR0Abs StdRam.S0 ++
    emitAssertLtAddr pcs.assertU32LtPc (t slot) StdRam.S0))

private def appendRef (base idx slot : Nat) :=
  emitStoreR0IdxFrom base (t idx) (t slot) ++ inc (t idx)

private def choose := Nodes.copy (t 13) Ram.ARG0 ++ (Nodes.copy (t 15) Ram.ARG1 ++
  ([insJal pcs.u32LtBoolPc] ++ (emitLoadAbs Ram.RET0 ++ (emitBeqImm 0 2540 ++
    Nodes.copy (t 15) (t 13)))))

private def step :=
  reference 14 CmOff.NODE_LEN ++ (appendRef Hop3ProdRam.zeros 3 14 ++
    (Nodes.saveDegree 14 (t 15) ++ (choose ++ Messages.advance (t 12) 2428)))

def main := header 3 CmOff.ZERO_OFF CmOff.ZERO_LEN Hop3ProdRam.maxZeros ++
  (emitStoreR0Abs (t 13) ++ (Messages.test (t 10) (t 12) 2550 ++
    (step ++ place CmOff.USER_MAX (t 13))))

theorem main_length : main.length = 203 := by rfl

end Zeros

def ProductionRom.checkZeros (prog : Array VmInstr) : Bool :=
  ProductionRom.checkNodes prog && checkAt prog 2359 Zeros.main

namespace Zeros

private structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3Phase1ParseSubsCode prog pcs
  opening : CodeAt prog 2359 (header 3 CmOff.ZERO_OFF CmOff.ZERO_LEN Hop3ProdRam.maxZeros)
  maxInit : CodeAt prog 2423 (emitStoreR0Abs (t 13))
  branch : CodeAt prog 2428 (Messages.test (t 10) (t 12) 2550)
  body : CodeAt prog 2436 step
  finish : CodeAt prog 2550 (place CmOff.USER_MAX (t 13))

private theorem checked (ok : ProductionRom.checkZeros prog = true) : Checked prog := by
  obtain ⟨prev,rom⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sub,_,_,_,_,_⟩ := Entry.checked (Bool.and_eq_true_iff.mp prev).1
  obtain ⟨a,c1⟩ := codeAt_split (checkAt_iff.mp rom) (n := 64) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 5) rfl
  obtain ⟨c,c3⟩ := codeAt_split c2 (n := 8) rfl
  obtain ⟨d,e⟩ := codeAt_split c3 (n := 114) rfl
  exact ⟨sub,a,b,c,d,e⟩

end Zeros

namespace Zeros

variable {slot off len cap : Nat}

/-- In addition to application RAM, preserve the handle, stack pointer and constant one. -/
def protectedRam (a : Nat) :=
  (a = Ram.B2_NEXT_H ∨ a = Ram.CONST_ONE) ∨ a = Ram.SP ∨ StdRam.APP_BASE ≤ a

private theorem scratch {a : Nat} (ha : protectedRam a) :
    a ≠ StdRam.S0 ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 := by
  unfold protectedRam StdRam.APP_BASE Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP at ha
  unfold StdRam.S0 Ram.ARG0 Ram.ARG1 Ram.RET0
  omega

private theorem reg (j : Nat) : protectedRam (t j) :=
  .inr (.inr (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE; omega))

private theorem metadata (ci off : Nat) : protectedRam (cm ci off) :=
  .inr (.inr (by unfold cm Hop3ProdRam.circMeta StdRam.APP_BASE; omega))

private theorem apart (ci off : Nat) {j : Nat} (small : j < 20) : t j ≠ cm ci off := by
  unfold t Hop3ProdRam.t Hop3ProdRam.tBase cm Hop3ProdRam.circMeta
  omega

private theorem cm_addr {m : Mem} (index : m (t 0) = cell ci) (small : ci < Hop3ProdRam.maxCirc) :
    16*(m (t 0)).c0.toNat+(Hop3ProdRam.circMeta+off) = cm ci off := by
  rw [index]
  change 16*(Goldilocks.ofNat ci).toNat + _ = _
  rw [gl_toNat_ofNat_of_lt (small.trans (by decide))]
  unfold cm
  omega

private theorem exec_place {value : Goldilocks} (small : ci < Hop3ProdRam.maxCirc)
    (field : off < 16) (addr : slot < 20) (code : CodeAt prog pc (place off (t slot))) :
    exec prog pubIo tape pc (pc+12)
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t slot) = GoldilocksExt5.embed value)
      (fun s u => u.mem = memWrite s.mem (cm ci off) (GoldilocksExt5.embed value)) := by
  intro f s hp ⟨index,val⟩ run
  have eq := cm_addr (off := off) index small
  obtain ⟨g,u,hg,hu,pu,⟨_,mu,_⟩,ru⟩ :=
    exec_emitStoreCm (by decide) (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order; omega)
      code f s hp (by dsimp only; rw [eq]; unfold Hop3ProdRam.maxCirc at small
                      unfold cm Hop3ProdRam.circMeta Goldilocks.order; omega) run
  rw [eq,val] at mu
  exact ⟨g,u,hg,hu,pu,mu,ru⟩

private theorem exec_read {value : Goldilocks} (small : ci < Hop3ProdRam.maxCirc)
    (field : off < 16) (code : CodeAt prog pc (read off)) :
    exec prog pubIo tape pc (pc+6)
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci off) = GoldilocksExt5.embed value)
      (fun s u => u.mem = s.mem ∧ u.r0 = value) := by
  intro f s hp ⟨index,val⟩ run
  have eq := cm_addr (off := off) index small
  obtain ⟨g,u,hg,hu,pu,⟨_,_,got,mu,_⟩,ru⟩ :=
    exec_emitLoadCm (by decide) code f s hp
      (by dsimp only; rw [eq]; unfold Hop3ProdRam.maxCirc at small
          unfold cm Hop3ProdRam.circMeta Goldilocks.order; omega) run
  rw [eq,val] at got
  exact ⟨g,u,hg,hu,pu,⟨mu,got⟩,ru⟩

private def headerFrame (ci off len a : Nat) :=
  protectedRam a ∧ a ≠ cm ci off ∧ a ≠ cm ci len ∧ a ≠ t 10 ∧ a ≠ t 12

private theorem exec_header (sub : Hop3Phase1ParseSubsCode prog pcs)
    (small : ci < Hop3ProdRam.maxCirc) (addr : slot < 10)
    (f1 : off < 16) (f2 : len < 16) (ne : off ≠ len)
    (ord : pc+58 < Goldilocks.order) (capOrd : cap+1 < 2^32)
    (code : CodeAt prog pc (header slot off len cap)) :
    exec prog pubIo tape pc (pc+64)
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t slot) = cell cursor)
      (fun s u => ∃ num, num < Goldilocks.order ∧ (Goldilocks.ofNat (cursor+num)).toNat ≤ cap ∧
        u.r0 = Goldilocks.ofNat 0 ∧ u.mem (cm ci off) = cell cursor ∧
        u.mem (cm ci len) = cell num ∧ u.mem (t 10) = cell num ∧ u.mem (t 12) = cell 0 ∧
        MemAgreeOn (headerFrame ci off len) s.mem u.mem) := by
  obtain ⟨first,c1⟩ := codeAt_split code (n := 12) rfl
  obtain ⟨rd,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨second,c3⟩ := codeAt_split c2 (n := 12) rfl
  obtain ⟨sum,c4⟩ := codeAt_split c3 (n := 13) rfl
  obtain ⟨test,start⟩ := codeAt_split c4 (n := 15) rfl
  intro f s hp ⟨index,cur⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_place (value := Goldilocks.ofNat cursor) small f1 (by omega) first f s hp ⟨index,cur⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨raw,_,mv⟩,rv⟩ := Nodes.exec_scalar (by decide) rd g u pu trivial ru
  let num := raw.toNat
  have mv' : v.mem = memWrite u.mem (t 10) (cell num) := by unfold num; rw [mv,cell,gl_ofNat_toNat]
  have store : v.mem (t 10) = cell num := by rw [mv',memWrite_same]
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    exec_place (value := Goldilocks.ofNat num) small f2 (by decide) second j v pv
      ⟨by rw [mv,memWrite_ne (by decide),mu,memWrite_ne (apart _ _ (by decide)),index],store⟩ rv
  have slotOrd : t slot < Goldilocks.order := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order
    omega
  obtain ⟨l,z,hl,hz,pz,mz,rz⟩ :=
    Messages.exec_sum (x := cursor) (y := num) slotOrd (by decide) (by decide) sum k w pw
      ⟨by rw [mw,memWrite_ne (apart _ _ (by omega)),mv,
         memWrite_ne (by unfold t Hop3ProdRam.t; omega),mu,memWrite_ne (apart _ _ (by omega)),cur],
       by rw [mw,memWrite_ne (apart _ _ (by decide)),store]⟩ rw'
  obtain ⟨r,x,hr,hx,px,⟨bound,app⟩,rx⟩ :=
    exec_emitAssertLeImm sub.failTrap sub.assertOrd ord (by decide) capOrd
      sub.cAssertU32Lt test l z pz trivial rz
  rw [mz,memWrite_same] at bound
  obtain ⟨a,y,ha,hy,py,⟨my,zero⟩,ry⟩ :=
    Initialize.exec_set (a := t 12) (v := 0) (by decide) start r x px trivial rx
  have after (q : Nat) (reg : protectedRam q) (away : q ≠ t 12) : y.mem q = w.mem q := by
    obtain ⟨s0,a0,a1,_⟩ := scratch reg
    rw [my,memWrite_ne away,app _ ⟨a0,a1⟩,mz,memWrite_ne s0]
  refine ⟨a,y,by omega,by omega,py,
    ⟨num,gl_toNat_lt_order _,bound,zero,?_,?_,?_,by rw [my,memWrite_same],?_⟩,ry⟩
  · rw [after _ (metadata _ _) (apart _ _ (by decide)).symm,mw,
      memWrite_ne (by unfold cm; omega),mv,memWrite_ne (apart _ _ (by decide)).symm,
      mu,memWrite_same]
  · rw [after _ (metadata _ _) (apart _ _ (by decide)).symm,mw,memWrite_same]
  · rw [after _ (reg _) (by decide),mw,memWrite_ne (apart _ _ (by decide)),store]
  · intro q hq
    obtain ⟨p,o,l',a10,a12⟩ := hq
    rw [after _ p a12,mw,memWrite_ne l',mv,memWrite_ne a10,mu,memWrite_ne o]

end Zeros

namespace Zeros

variable {slot field base idx : Nat}

private theorem exec_reference (sub : Hop3Phase1ParseSubsCode prog pcs)
    (small : ci < Hop3ProdRam.maxCirc) (target : slot = 14 ∨ slot = 18)
    (off : field < 16) (lim : count ≤ Hop3ProdRam.maxNodes)
    (ord : pc+34 < Goldilocks.order) (code : CodeAt prog pc (reference slot field)) :
    exec prog pubIo tape pc (pc+34)
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci field) = cell count)
      (fun s u => (∃ j < count, u.mem (t slot) = cell j) ∧
        MemAgreeOn (fun a => protectedRam a ∧ a ≠ t slot) s.mem u.mem) := by
  obtain ⟨rd,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨load,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨put,test⟩ := codeAt_split c2 (n := 5) rfl
  have addr : t slot < Goldilocks.order := by rcases target with rfl|rfl <;> decide
  intro f s hp ⟨index,num⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨x,_,mu⟩,ru⟩ := Nodes.exec_scalar addr rd f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,val⟩,rv⟩ := exec_read (value := Goldilocks.ofNat count) small off load
    g u pu ⟨by rw [mu,memWrite_ne (by rcases target with rfl|rfl <;> decide),index],
      by rw [mu,memWrite_ne (apart _ _ (by omega)).symm,num]⟩ ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitStoreR0Abs (by decide) put j v pv trivial rv
  have mw : w.mem = memWrite u.mem StdRam.S0 (cell count) := by rw [ew,mv,val]
  obtain ⟨l,z,hl,hz,pz,⟨bound,_,app⟩,rz⟩ := exec_emitAssertLtAddr sub.failTrap sub.assertOrd ord
    addr (by decide) (by decide) sub.cAssertU32Lt test k w pw trivial rw'
  rw [mw,memWrite_ne (scratch (reg _)).1,memWrite_same,mu,memWrite_same] at bound
  change x.toNat < (Goldilocks.ofNat count).toNat at bound
  rw [gl_toNat_ofNat_of_lt (lim.trans_lt (by decide))] at bound
  refine ⟨l,z,by omega,by omega,pz,⟨⟨x.toNat,bound,?_⟩,?_⟩,rz⟩
  · obtain ⟨ns,n0,n1,_⟩ := scratch (reg slot)
    rw [app _ ⟨n0,n1⟩,mw,memWrite_ne ns,mu,memWrite_same,cell,gl_ofNat_toNat]
  · intro a ha
    obtain ⟨ns,n0,n1,_⟩ := scratch ha.1
    rw [app _ ⟨n0,n1⟩,mw,memWrite_ne ns,mu,memWrite_ne ha.2]

private theorem exec_append {j : Nat}
    (low : Hop3ProdRam.zeros ≤ base) (high : base ≤ Hop3ProdRam.lkpArgs)
    (bounded : cursor ≤ size) (index : idx < 10) (arg : slot < 20)
    (code : CodeAt prog pc (appendRef base idx slot)) :
    exec prog pubIo tape pc (pc+21)
      (fun s => s.mem (t idx) = cell cursor ∧ s.mem (t slot) = cell j)
      (fun s u => base+cursor < size ∧
        u.mem = memWrite (memWrite s.mem (base+cursor) (cell j)) (t idx) (cell (cursor+1))) := by
  obtain ⟨store,inc⟩ := codeAt_split code (n := 12) rfl
  intro f s hp ⟨count,ref⟩ run
  have idxOrd : t idx < Goldilocks.order := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order; omega
  have argOrd : t slot < Goldilocks.order := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order; omega
  have addr : (s.mem (t idx)).c0.toNat+base = base+cursor := by
    rw [count]
    change (Goldilocks.ofNat cursor).toNat+_ = _
    rw [gl_toNat_ofNat_of_lt (bounded.trans_lt (by decide)),Nat.add_comm]
  have lim : base+cursor < Goldilocks.order := by
    have ord : Hop3ProdRam.lkpArgs+size < Goldilocks.order := by decide
    omega
  obtain ⟨g,u,hg,hu,pu,⟨inside,mu,_⟩,ru⟩ :=
    exec_emitStoreR0IdxFrom idxOrd argOrd store f s hp
      (by dsimp only; rw [addr]; exact lim) run
  rw [addr] at inside mu
  rw [ref] at mu
  obtain ⟨k,z,hk,hz,pz,mz,rz⟩ :=
    Initialize.exec_inc (v := cursor) idxOrd inc g u pu
      (by dsimp only; rw [mu,memWrite_ne (by unfold Hop3ProdRam.zeros at low
                                             unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega),count]) ru
  rw [mu] at mz
  exact ⟨k,z,hk.trans hg,hu.trans hz,pz,⟨inside,mz⟩,rz⟩

private theorem ordinary (start num cap : Nat) (small : start+num ≤ size)
    (bound : (Goldilocks.ofNat (start+num)).toNat ≤ cap) : start+num ≤ cap := by
  rw [gl_toNat_ofNat_of_lt (small.trans_lt (by decide))] at bound
  exact bound

end Zeros

namespace Zeros

variable {slot a : Nat}

private theorem exec_degree (lim : slot = 14) (idx : a < i)
    (span : nodeCur+i ≤ Hop3ProdRam.maxNodes)
    (code : CodeAt prog pc (Nodes.degree slot)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+12)
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t slot) = cell a ∧ Nodes.Degrees s.mem nodeCur i)
      (fun s u => u.mem = s.mem ∧ u.r0.toNat < 1024) := by
  obtain ⟨base,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨rd,ops⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp ⟨cur,operandVal,ready⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ := exec_emitLoadAbs (by decide) base f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_emitLoadAbs (by rw [lim]; decide) rd f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_addR 2 (by decide) (codeAt_head ops) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_addi Hop3ProdRam.nodeMeta (ops 1 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_movFromR0 1 (by decide) (ops 2 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,⟨_,e7⟩,r7⟩ :=
    exec_loadMem (off := 0) (ops 3 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_ext5GetLimb 4 (by decide) (ops 4 (by decide)) f7 s7 p7 trivial r7
  have addr : (s6.r1.add (Goldilocks.ofNat 0)).toNat = Hop3ProdRam.nodeMeta+nodeCur+a := by
    simp only [e6,e5,e4,e3,e2,e1,VmState.setReg,VmState.getReg,cur,operandVal,
      cell,GoldilocksExt5.embed,gl_add_ofNat_eq,Nat.add_zero]
    rw [gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxNodes at span
                                 unfold Hop3ProdRam.nodeMeta Goldilocks.order; omega)]
    omega
  rw [addr] at e7
  have m6 : s6.mem = s.mem := by rw [e6,e5,e4,e3,e2,e1]; rfl
  exact ⟨g,u,by omega,by omega,pu,by rw [eu,e7,m6]; exact ⟨rfl,ready a idx⟩,ru⟩

private theorem save_degree {dst : Nat} (lim : slot = 14) (idx : a < i)
    (span : nodeCur+i ≤ Hop3ProdRam.maxNodes) (dstOrd : dst < Goldilocks.order)
    (code : CodeAt prog pc (Nodes.saveDegree slot dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+17)
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t slot) = cell a ∧ Nodes.Degrees s.mem nodeCur i)
      (fun s u => ∃ degree < 1024, u.mem = memWrite s.mem dst (cell degree)) := by
  obtain ⟨ld,put⟩ := codeAt_split code (n := 12) rfl
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨mu,small⟩,ru⟩ :=
    exec_degree lim idx span ld f s hp input run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs dstOrd put g u pu trivial ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨u.r0.toNat,small,by rw [ev,mu,cell,gl_ofNat_toNat]⟩,rv⟩


private theorem exec_max {old fresh : Nat} (code : CodeAt prog 2508 choose) (rom : Checked prog)
    (small : old < 1024) (small' : fresh < 1024) :
    exec prog pubIo tape 2508 2540
      (fun s => s.mem (t 13) = cell old ∧ s.mem (t 15) = cell fresh)
      (fun s u => u.mem (t 13) = cell (max old fresh) ∧
        MemAgreeOn (fun a => protectedRam a ∧ a ≠ t 13) s.mem u.mem) := by
  obtain ⟨a,c1⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨jal,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨load,c4⟩ := codeAt_split c3 (n := 3) rfl
  obtain ⟨test,copy⟩ := codeAt_split c4 (n := 4) rfl
  intro f s hp ⟨prev,deg⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := Initialize.exec_copy (by decide) (by decide) a f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ := Initialize.exec_copy (by decide) (by decide) b g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_jal (target := pcs.u32LtBoolPc) (by decide) (codeAt_head jal) j v pv trivial rv
  have mw : w.mem = v.mem := by rw [ew]
  have first : (w.mem Ram.ARG0).c0.toNat = old := by
    rw [mw,mv,memWrite_ne (by decide),mu,memWrite_same,prev]
    exact gl_toNat_ofNat_of_lt (small.trans (by decide))
  have second : (w.mem Ram.ARG1).c0.toNat = fresh := by
    rw [mw,mv,memWrite_same,mu,memWrite_ne (by decide),deg]
    exact gl_toNat_ofNat_of_lt (small'.trans (by decide))
  obtain ⟨l,z,hl,hz,pz,⟨mz,_⟩,rz⟩ :=
    exec_subH3U32LtBool (retPc := 2525) (by decide) (by decide) rom.sub.cU32LtBool k w pw
      ⟨by rw [ew],by rw [first]; omega,by rw [second]; omega⟩ rw'
  rw [first,second] at mz
  obtain ⟨r,x,hr,hx,px,ex,rx⟩ := exec_emitLoadAbs (by decide) load l z pz trivial rz
  obtain ⟨j',y,hj',hy,ry,jump⟩ := exec_emitBeqImm_split (by decide) test px rx
  have same (q : Nat) (hq : protectedRam q) : x.mem q = s.mem q := by
    obtain ⟨_,a0,a1,ret⟩ := scratch hq
    have mx : x.mem = z.mem := by rw [ex]
    rw [mx,mz,memWrite_ne ret,mw,mv,memWrite_ne a1,mu,memWrite_ne a0]
  have result : x.r0 = Goldilocks.ofNat (if old < fresh then 1 else 0) := by
    rw [ex,mz,memWrite_same]; rfl
  rcases jump with ⟨eq,ey⟩|⟨ne,ey⟩
  · have le : fresh ≤ old := by
      by_contra! lt
      rw [result,ite_eq_left lt] at eq
      exact (by decide : Goldilocks.ofNat 1 ≠ Goldilocks.ofNat 0) eq
    have my : y.mem = x.mem := by rw [ey]
    exact ⟨j',y,by omega,by omega,by rw [ey],⟨by rw [my,same _ (reg _),prev,max_eq_left le],
      fun q hq => (congrFun my q).trans (same q hq.1)⟩,ry⟩
  · have lt : old < fresh := by
      by_contra bad
      exact ne (by rw [result,ite_eq_right bad])
    have my : y.mem = x.mem := by rw [ey]
    obtain ⟨d,q,hd,hq,pq,mq,rq⟩ :=
      Initialize.exec_copy (by decide) (by decide) copy j' y (by rw [ey]) trivial ry
    exact ⟨d,q,by omega,by omega,pq,
      ⟨by rw [mq,memWrite_same,my,same _ (reg _),deg,max_eq_right lt.le]; rfl,
       fun a ha => by rw [mq,memWrite_ne ha.2,my,same _ ha.1]⟩,rq⟩

end Zeros

namespace Zeros

private def bodyFrame (start stop a : Nat) :=
  protectedRam a ∧ a ≠ t 3 ∧ ¬ (t 12 ≤ a ∧ a ≤ t 15) ∧
    ¬ (Hop3ProdRam.zeros+start ≤ a ∧ a < Hop3ProdRam.zeros+stop)

private structure State (m : Mem) (ci nodeCur count len i cursor user : Nat) : Prop where
  index : m (t 0) = cell ci
  node : m (t 1) = cell nodeCur
  len_cm : m (cm ci CmOff.NODE_LEN) = cell count
  zeros : m (t 10) = cell len
  iter : m (t 12) = cell i
  num : m (t 3) = cell cursor
  degree : m (t 13) = cell user
  degrees : Nodes.Degrees m nodeCur count

private theorem logic_slot {a b k : Nat} (low : k < 12) (ne : k ≠ 3) :
    bodyFrame a b (t k) := by
  refine ⟨reg _,?_,?_,?_⟩
  all_goals dsimp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.zeros]; omega

private theorem keep_nodes {m m' : Mem} {start stop : Nat} (span : nodeCur+count ≤ Hop3ProdRam.maxNodes)
    (degrees : Nodes.Degrees m nodeCur count) (app : MemAgreeOn (bodyFrame start stop) m m') :
    Nodes.Degrees m' nodeCur count := by
  intro j hj
  rw [app _ (by
    unfold Hop3ProdRam.maxNodes at span
    unfold bodyFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
      Hop3ProdRam.zeros StdRam.APP_BASE
    omega)]
  exact degrees j hj

private theorem cm_slot {a b off : Nat} (small : ci < Hop3ProdRam.maxCirc) (lim : off < 16) :
    bodyFrame a b (cm ci off) := by
  unfold Hop3ProdRam.maxCirc at small
  exact ⟨metadata _ _,(apart _ _ (by decide)).symm,
    by unfold cm t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega,
    by unfold cm Hop3ProdRam.circMeta Hop3ProdRam.zeros; omega⟩

variable {len user : Nat}

private theorem exec_step (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (span : nodeCur+count ≤ Hop3ProdRam.maxNodes) (bounded : cursor ≤ size) (lim : user < 1024) :
    exec prog pubIo tape 2436 2428 (fun s => State s.mem ci nodeCur count len i cursor user)
      (fun s u => ∃ j < count, ∃ user' < 1024, Hop3ProdRam.zeros+cursor < size ∧
        u.mem (Hop3ProdRam.zeros+cursor) = cell j ∧
        State u.mem ci nodeCur count len (i+1) (cursor+1) user' ∧
        MemAgreeOn (bodyFrame cursor (cursor+1)) s.mem u.mem) := by
  obtain ⟨ref,c1⟩ := codeAt_split rom.body (n := 34) rfl
  obtain ⟨store,c2⟩ := codeAt_split c1 (n := 21) rfl
  obtain ⟨load,c3⟩ := codeAt_split c2 (n := 17) rfl
  obtain ⟨update,advance⟩ := codeAt_split c3 (n := 32) rfl
  intro f s hp live run
  obtain ⟨g,u,hg,hu,pu,⟨⟨j,hj,val⟩,app⟩,ru⟩ :=
    exec_reference (count := count) rom.sub small (.inl rfl) (by decide) (by omega)
      (by decide) ref f s hp ⟨live.index,live.len_cm⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨inside,mv⟩,rv⟩ :=
    exec_append (j := j) le_rfl (by decide) bounded (by decide) (by decide) store g u pu
      ⟨(app _ ⟨reg _,by decide⟩).trans live.num,val⟩ ru
  have above (q : Nat) (less : q < 20) : t q ≠ Hop3ProdRam.zeros+cursor := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.zeros; omega
  have early : MemAgreeOn (bodyFrame cursor (cursor+1)) s.mem v.mem := by
    intro a ha
    obtain ⟨p,h3,temp,range⟩ := ha
    rw [mv,memWrite_ne h3,memWrite_ne (by omega),
      app _ ⟨p,by unfold t Hop3ProdRam.t at temp ⊢; omega⟩]
  have saved (q : Nat) (l : q < 20) (n3 : q ≠ 3) (n14 : q ≠ 14) : v.mem (t q) = s.mem (t q) := by
    rw [mv,memWrite_ne (by unfold t Hop3ProdRam.t; omega),memWrite_ne (above q l),
      app _ ⟨reg _,by unfold t Hop3ProdRam.t; omega⟩]
  obtain ⟨l,w,hl,hw,pw,⟨fresh,hd,mw⟩,rw'⟩ :=
    save_degree rfl hj span (by decide) load k v pv
      ⟨(early _ (logic_slot (by decide) (by decide))).trans live.node,
       by rw [mv,memWrite_ne (by decide),memWrite_ne (above _ (by decide)),val],
       keep_nodes span live.degrees early⟩ rv
  obtain ⟨r,x,hr,hx,px,⟨maximum,app'⟩,rx⟩ := exec_max update rom lim hd l w pw
    ⟨by rw [mw,memWrite_ne (by decide),saved _ (by decide) (by decide) (by decide),live.degree],
     by rw [mw,memWrite_same]⟩ rw'
  obtain ⟨b,z,hb,hz,pz,mz,rz⟩ :=
    Messages.exec_advance (i := i) (by decide) (by decide) advance r x px
      (by dsimp only; rw [app' _ ⟨reg _,by decide⟩,mw,memWrite_ne (by decide),
        saved _ (by decide) (by decide) (by decide),live.iter]) rx
  have frame : MemAgreeOn (bodyFrame cursor (cursor+1)) s.mem z.mem := by
    intro a ha
    have temp := ha.2.2.1
    unfold t Hop3ProdRam.t at temp
    rw [mz,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      app' _ ⟨ha.1,by unfold t Hop3ProdRam.t; omega⟩,mw,
      memWrite_ne (by unfold t Hop3ProdRam.t; omega),early _ ha]
  refine ⟨b,z,by omega,by omega,pz,⟨j,hj,max user fresh,by omega,inside,?_,
    ⟨(frame _ (logic_slot (by decide) (by decide))).trans live.index,
     (frame _ (logic_slot (by decide) (by decide))).trans live.node,
     (frame _ (cm_slot small (by decide))).trans live.len_cm,
     (frame _ (logic_slot (by decide) (by decide))).trans live.zeros,
     by rw [mz,memWrite_same],?_,by rw [mz,memWrite_ne (by decide),maximum],
     keep_nodes span live.degrees frame⟩,frame⟩,rz⟩
  · rw [mz,memWrite_ne (above _ (by decide)).symm,app' _
      ⟨.inr (.inr (by unfold StdRam.APP_BASE Hop3ProdRam.zeros; omega)),(above _ (by decide)).symm⟩,
      mw,memWrite_ne (above _ (by decide)).symm,mv,memWrite_ne (above _ (by decide)).symm,
      memWrite_same]
  · rw [mz,memWrite_ne (by decide),app' _ ⟨reg _,by decide⟩,mw,memWrite_ne (by decide),mv,memWrite_same]

end Zeros

namespace Zeros

variable {len user : Nat}

/-- All zero references name existing nodes. -/
def Cells (m : Nat → GoldilocksExt5) (start count : Nat) (zs : Array Nat) : Prop :=
  ∀ j (hj : j < zs.size), zs[j]'hj < count ∧
    m (Hop3ProdRam.zeros+start+j) = cell (zs[j]'hj)

private theorem cons_cells {m : Mem} {zs : Array Nat} {head : Nat}
    (small : head < count) (val : m (Hop3ProdRam.zeros+cursor) = cell head)
    (tail : Cells m (cursor+1) count zs) :
    Cells m cursor count (#[head] ++ zs) := by
  intro j hj
  cases j with
  | zero =>
    rw [Array.getElem_append_left (by simp)]
    exact ⟨small,val⟩
  | succ j =>
    simp only [Array.size_append,Array.size_singleton] at hj
    rw [Array.getElem_append_right (by simp)]
    simp only [Array.size_singleton,Nat.add_sub_cancel]
    rw [show Hop3ProdRam.zeros+cursor+(j+1) = Hop3ProdRam.zeros+(cursor+1)+j by omega]
    exact tail j (by omega)

private theorem exec_loop (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (span : nodeCur+count ≤ Hop3ProdRam.maxNodes) (ord : len < Goldilocks.order)
    (remaining : Nat) (eq : i+remaining = len) (bounded : cursor ≤ size) (lim : user < 1024) :
    exec prog pubIo tape 2428 2550 (fun s => State s.mem ci nodeCur count len i cursor user)
      (fun s u => ∃ zs user', user' < 1024 ∧ cursor+remaining ≤ size ∧
        State u.mem ci nodeCur count len len (cursor+remaining) user' ∧
        zs.size = remaining ∧ Cells u.mem cursor count zs ∧
        MemAgreeOn (bodyFrame cursor (cursor+remaining)) s.mem u.mem) := by
  induction remaining generalizing i cursor user with
  | zero =>
    intro f s hp live run
    have done : i = len := eq
    subst i
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := len) (n := len) (by decide) (by decide) (by decide)
        rom.branch le_rfl ord f s hp ⟨live.iter,live.zeros⟩ run
    rw [ite_eq_left rfl] at pu
    refine ⟨g,u,hg,hu,pu,⟨#[],user,lim,bounded,?_,rfl,fun j hj => by simp at hj,?_⟩,ru⟩
    · rw [mu]; exact live
    · rw [mu]; exact memAgreeOn_refl
  | succ r ih =>
    intro f s hp live run
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := i) (n := len) (by decide) (by decide) (by decide)
        rom.branch (by omega) ord f s hp ⟨live.iter,live.zeros⟩ run
    rw [ite_eq_right (show i ≠ len by omega)] at pu
    obtain ⟨k,v,hk,hv,pv,⟨j,hj,fresh,high,inside,val,next,app⟩,rv⟩ :=
      exec_step (len := len) (i := i) rom small span bounded lim g u pu
        (by dsimp only; rw [mu]; exact live) ru
    obtain ⟨l,w,hl,hw,pw,⟨zs,user',maxBound,space,final,length,cells,app'⟩,rw'⟩ :=
      ih (i := i+1) (cursor := cursor+1) (user := fresh) (by omega) (by omega) high
        k v pv next rv
    have addr : bodyFrame (cursor+1) (cursor+1+r) (Hop3ProdRam.zeros+cursor) := by
      unfold bodyFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.zeros StdRam.APP_BASE
      omega
    have same : cursor+1+r = cursor+(r+1) := by omega
    rw [same] at space final
    rw [mu] at app
    refine ⟨l,w,by omega,by omega,pw,⟨#[j] ++ zs,user',maxBound,space,final,
      by rw [Array.size_append,Array.size_singleton,length]; omega,
      cons_cells hj ((app' _ addr).trans val) cells,?_⟩,rw'⟩
    intro a ha
    obtain ⟨p,ne,temps,range⟩ := ha
    rw [app' _ ⟨p,ne,temps,by omega⟩,app _ ⟨p,ne,temps,by omega⟩]

private def initFrame (ci a : Nat) :=
  headerFrame ci CmOff.ZERO_OFF CmOff.ZERO_LEN a ∧ a ≠ t 13

private theorem exec_start (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc) :
    exec prog pubIo tape 2359 2428
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 1) = cell nodeCur ∧ s.mem (t 3) = cell cursor ∧
        s.mem (cm ci CmOff.NODE_LEN) = cell count ∧ Nodes.Degrees s.mem nodeCur count)
      (fun s u => ∃ len, len < Goldilocks.order ∧
        (Goldilocks.ofNat (cursor+len)).toNat ≤ Hop3ProdRam.maxZeros ∧
        State u.mem ci nodeCur count len 0 cursor 0 ∧
        u.mem (cm ci CmOff.ZERO_OFF) = cell cursor ∧ u.mem (cm ci CmOff.ZERO_LEN) = cell len ∧
        MemAgreeOn (initFrame ci) s.mem u.mem) := by
  intro f s hp ⟨idx,cur,num,nodes,ready⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨len,ord,space,z,first,last,n,iter,app⟩,ru⟩ :=
    exec_header (cursor := cursor) rom.sub small (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rom.opening f s hp ⟨idx,num⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_zero (by decide) rom.maxInit g u pu z ru
  have frame : MemAgreeOn (initFrame ci) s.mem v.mem :=
    fun q hq => by rw [mv,memWrite_ne hq.2,app _ hq.1]
  have low (k : Nat) (hk : k < 10) : initFrame ci (t k) := by
    exact ⟨⟨reg _,apart _ _ (by omega),apart _ _ (by omega),
      by unfold t Hop3ProdRam.t; omega,by unfold t Hop3ProdRam.t; omega⟩,
      by unfold t Hop3ProdRam.t; omega⟩
  have cmOk : initFrame ci (cm ci CmOff.NODE_LEN) := by
    exact ⟨⟨metadata _ _,by unfold cm CmOff.NODE_LEN CmOff.ZERO_OFF; omega,
      by unfold cm CmOff.NODE_LEN CmOff.ZERO_LEN; omega,(apart _ _ (by decide)).symm,
      (apart _ _ (by decide)).symm⟩,(apart _ _ (by decide)).symm⟩
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨len,ord,space,
    ⟨(frame _ (low _ (by decide))).trans idx,(frame _ (low _ (by decide))).trans cur,
     (frame _ cmOk).trans nodes,by rw [mv,memWrite_ne (by decide),n],
     by rw [mv,memWrite_ne (by decide),iter],(frame _ (low _ (by decide))).trans num,
     by rw [mv,memWrite_same],?_⟩,?_,?_,frame⟩,rv⟩
  · intro k hk
    rw [frame _ (by
      unfold Hop3ProdRam.maxCirc at small
      unfold initFrame headerFrame protectedRam cm t Hop3ProdRam.t Hop3ProdRam.tBase
        Hop3ProdRam.nodeMeta Hop3ProdRam.circMeta StdRam.APP_BASE CmOff.ZERO_OFF CmOff.ZERO_LEN
      omega)]
    exact ready k hk
  · rw [mv,memWrite_ne (apart _ _ (by decide)).symm,first]
  · rw [mv,memWrite_ne (apart _ _ (by decide)).symm,last]

end Zeros

namespace Zeros

def frame (ci start stop a : Nat) :=
  initFrame ci a ∧ bodyFrame start stop a ∧ a ≠ cm ci CmOff.USER_MAX

structure Done (m : Nat → GoldilocksExt5) (ci start count user : Nat) (zs : Array Nat) : Prop where
  span : start+zs.size ≤ Hop3ProdRam.maxZeros
  max_lt : user < 1024
  zero_off : m (cm ci CmOff.ZERO_OFF) = cell start
  zero_len : m (cm ci CmOff.ZERO_LEN) = cell zs.size
  max_cell : m (cm ci CmOff.USER_MAX) = cell user
  cursor : m (t 3) = cell (start+zs.size)
  cells : Cells m start count zs

private theorem post {m m' : Mem} {zs : Array Nat} {user : Nat}
    (small : ci < Hop3ProdRam.maxCirc)
    (span : cursor+zs.size ≤ Hop3ProdRam.maxZeros) (lim : user < 1024)
    (live : State m ci nodeCur count zs.size zs.size (cursor+zs.size) user)
    (off : m (cm ci CmOff.ZERO_OFF) = cell cursor) (len : m (cm ci CmOff.ZERO_LEN) = cell zs.size)
    (cells : Cells m cursor count zs)
    (store : m' = memWrite m (cm ci CmOff.USER_MAX) (cell user)) :
    Done m' ci cursor count user zs := by
  refine ⟨span,lim,?_,?_,by rw [store,memWrite_same],?_,?_⟩
  · rw [store,memWrite_ne (by unfold cm CmOff.ZERO_OFF CmOff.USER_MAX; omega),off]
  · rw [store,memWrite_ne (by unfold cm CmOff.ZERO_LEN CmOff.USER_MAX; omega),len]
  · rw [store,memWrite_ne (apart _ _ (by decide)),live.num]
  · intro j hj
    unfold Hop3ProdRam.maxCirc at small
    rw [store,memWrite_ne (by
      unfold Hop3ProdRam.zeros cm Hop3ProdRam.circMeta CmOff.USER_MAX; omega)]
    exact cells _ hj

end Zeros

open Zeros

/-- Decode the indexed zero table and place its count, starting offset
and maximum user degree in the circuit metadata. No natural bound on the
witness-supplied zero count is assumed. -/
theorem ProductionRom.decode_zeros_with_user (ok : ProductionRom.checkZeros prog = true)
    (small : ci < Hop3ProdRam.maxCirc) (span : nodeCur+count ≤ Hop3ProdRam.maxNodes)
    (initial : cursor ≤ Hop3ProdRam.maxZeros) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 2359 2562
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 1) = cell nodeCur ∧ s.mem (t 3) = cell cursor ∧
        s.mem (cm ci CmOff.NODE_LEN) = cell count ∧ Nodes.Degrees s.mem nodeCur count)
      (fun s u => ∃ zs user, Zeros.Done u.mem ci cursor count user zs ∧
        u.mem (Hop3ProdRam.t 13) = GoldilocksExt5.embed (Goldilocks.ofNat user) ∧
        MemAgreeOn (Zeros.frame ci cursor (cursor+zs.size)) s.mem u.mem) := by
  have rom := Zeros.checked ok
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨len,ord,bound,live,off,num,app⟩,ru⟩ :=
    exec_start (cursor := cursor) (nodeCur := nodeCur) (count := count) rom small f s hp input run
  obtain ⟨j,v,hj,hv,pv,⟨zs,user,lim,space,last,length,cells,kept⟩,rv⟩ :=
    exec_loop (i := 0) (user := 0) (cursor := cursor) rom small span ord len
      (Nat.zero_add _) (initial.trans (by decide)) (by decide) g u pu live ru
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    exec_place (value := Goldilocks.ofNat user) small (by decide) (by decide) rom.finish
      j v pv ⟨last.index,last.degree⟩ rv
  have ordinaryLen := ordinary cursor len _ space bound
  subst len
  refine ⟨k,w,by omega,by omega,pw,⟨zs,user,post small ordinaryLen lim last
    ((kept _ (cm_slot small (by decide))).trans off)
    ((kept _ (cm_slot small (by decide))).trans num) cells mw,
    by rw [mw,memWrite_ne (apart _ _ (by decide))]; exact last.degree,?_⟩,rw'⟩
  intro a ha
  rw [mw,memWrite_ne ha.2.2,kept _ ha.2.1,app _ ha.1]

/-- Table-only view for consumers which do not inspect the live user degree. -/
theorem ProductionRom.decode_zeros (ok : ProductionRom.checkZeros prog = true)
    (small : ci < Hop3ProdRam.maxCirc) (span : nodeCur+count ≤ Hop3ProdRam.maxNodes)
    (initial : cursor ≤ Hop3ProdRam.maxZeros) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 2359 2562
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 1) = cell nodeCur ∧ s.mem (t 3) = cell cursor ∧
        s.mem (cm ci CmOff.NODE_LEN) = cell count ∧ Nodes.Degrees s.mem nodeCur count)
      (fun s u => ∃ zs user, Zeros.Done u.mem ci cursor count user zs ∧
        MemAgreeOn (Zeros.frame ci cursor (cursor+zs.size)) s.mem u.mem) := by
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨zs,user,done,_,app⟩,ru⟩ :=
    ProductionRom.decode_zeros_with_user ok small span initial f s hp input run
  exact ⟨g,u,hg,hu,pu,⟨zs,user,done,app⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeros.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_zeros_with_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_zeros_with_user

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_zeros

end Cryptix.CertiWHIR.Exec.Hop3Rom

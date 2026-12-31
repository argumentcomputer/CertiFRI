import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Zeros

/-! # Hop 3 Phase 1 lookup table decoder

Metadata and argument cells are checked against the same stored lookup
prefix. The nested loops advance separate cursors for rows and arguments.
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
open private Initialize.exec_set Initialize.exec_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Nodes.scalar Nodes.copy Nodes.exec_scalar
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Messages.test Messages.exec_test Messages.advance Messages.exec_advance
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open Zeros (protectedRam)
open private Zeros.header Zeros.init Zeros.reference Zeros.appendRef Zeros.inc Zeros.checked
  Zeros.Checked Zeros.t Zeros.cm Zeros.exec_header Zeros.headerFrame Zeros.exec_reference Zeros.exec_append
  Zeros.ordinary Zeros.apart Zeros.scratch Zeros.reg Zeros.metadata
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Zeros

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {pc ci i count cursor : Nat}

namespace Lookups

private abbrev t := Hop3ProdRam.t
private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev cm (ci off : Nat) := Hop3ProdRam.circMeta+16*ci+off
private abbrev size := hop3Cdhz25ProdConfig.memSize
private abbrev exec (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) :=
  ExecLeadsP prog pubIo size tape

private def push (src : Nat) := emitLoadAbs (t src) ++ ([insMovFromR0 2] ++
  (emitLoadAbs StdRam.S0 ++ ([insMovToR0 2,insExt5MulXAddR0] ++ emitStoreAbs StdRam.S0)))

private def pack := (emitLoadAbs (t 15) ++ ([insExt5FromR0] ++ emitStoreAbs StdRam.S0)) ++
  (push 16 ++ push 14)

private def argCount := Nodes.scalar (t 15) ++ (Nodes.copy (t 5) (t 16) ++
  ([insMovFromR0 2] ++ (emitLoadAbs (t 15) ++ ([insAddR 2] ++
    (emitStoreR0Abs StdRam.S0 ++ emitAssertLeImm pcs.assertU32LtPc StdRam.S0 Hop3ProdRam.maxLkpArgs)))))

private def row := Zeros.reference 14 CmOff.LKP_PREF ++ (argCount ++ (pack ++
  (emitStoreIdxFrom Hop3ProdRam.lkpMeta (t 4) StdRam.S0 ++ (Zeros.inc (t 4) ++ Zeros.init (t 17)))))

private def args := Messages.test (t 15) (t 17) 2837 ++
  (Zeros.reference 18 CmOff.LKP_PREF ++
    (Zeros.appendRef Hop3ProdRam.lkpArgs 5 18 ++ Messages.advance (t 17) 2764))

def main := Zeros.header 4 CmOff.LKP_OFF CmOff.LKP_LEN Hop3ProdRam.maxLookups ++
  (Messages.test (t 10) (t 12) 2847 ++ (row ++ (args ++ Messages.advance (t 12) 2626)))

theorem main_length : main.length = 285 := by rfl

end Lookups

def ProductionRom.checkLookups (prog : Array VmInstr) : Bool :=
  ProductionRom.checkZeros prog && checkAt prog 2562 Lookups.main

namespace Lookups

private structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3Phase1ParseSubsCode prog pcs
  opening : CodeAt prog 2562 (Zeros.header 4 CmOff.LKP_OFF CmOff.LKP_LEN Hop3ProdRam.maxLookups)
  branch : CodeAt prog 2626 (Messages.test (t 10) (t 12) 2847)
  body : CodeAt prog 2634 row
  nested : CodeAt prog 2764 args
  next : CodeAt prog 2837 (Messages.advance (t 12) 2626)

private theorem checked (ok : ProductionRom.checkLookups prog = true) : Checked prog := by
  obtain ⟨prev,rom⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sub,_,_,_,_,_⟩ := Zeros.checked prev
  obtain ⟨a,c1⟩ := codeAt_split (checkAt_iff.mp rom) (n := 64) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨c,c3⟩ := codeAt_split c2 (n := 130) rfl
  obtain ⟨d,e⟩ := codeAt_split c3 (n := 73) rfl
  exact ⟨sub,a,b,c,d,e⟩

end Lookups

namespace Lookups

variable {slot mult off len argStart pref : Nat}

private def triple (mult off len : Nat) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat mult,Goldilocks.ofNat off,Goldilocks.ofNat len,
    Goldilocks.zero,Goldilocks.zero⟩

private def prepend (x : Goldilocks) (y : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨x,y.c0,y.c1,y.c2,y.c3⟩

private theorem exec_push {m : Mem} {y : GoldilocksExt5}
    (addr : slot < 20) (room : y.c4 = Goldilocks.zero) (code : CodeAt prog pc (push slot)) :
    exec prog pubIo tape pc (pc+12)
      (fun s => s.mem = memWrite m StdRam.S0 y)
      (fun _ u => u.mem = memWrite m StdRam.S0 (prepend (m (t slot)).c0 y)) := by
  obtain ⟨load,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨read,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨ops,save⟩ := codeAt_split c3 (n := 2) rfl
  intro f s hp input run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ :=
    exec_emitLoadAbs (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order; omega)
      load f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ := exec_emitLoadAbs (by decide) read f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_movToR0 2 (by decide) (codeAt_head ops) f3 s3 p3 trivial r3
  have acc : s4.e = y := by
    rw [e4,e3,e2,e1]
    change s.mem StdRam.S0 = _
    rw [input,memWrite_same]
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_ext5MulXAddR0 (ops 1 (by decide)) f4 s4 p4 (by dsimp only; rw [acc,room]) r4
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitStoreAbs (by decide) save f5 s5 p5 trivial r5
  have val : s4.r0 = (m (t slot)).c0 := by
    rw [e4,e3,e2,e1]
    change (s.mem (t slot)).c0 = _
    rw [input,memWrite_ne (Zeros.scratch (Zeros.reg _)).1]
  have m4 : s4.mem = memWrite m StdRam.S0 y := by rw [e4,e3,e2,e1]; exact input
  refine ⟨g,u,by omega,by omega,pu,?_,ru⟩
  simp only [eu,e5,acc,val,m4,prepend]
  funext a
  by_cases eq : a = StdRam.S0
  · rw [eq,memWrite_same,memWrite_same]
  · rw [memWrite_ne eq,memWrite_ne eq,memWrite_ne eq]

private theorem exec_pack (code : CodeAt prog 2707 pack) :
    exec prog pubIo tape 2707 2738
      (fun s => s.mem (t 14) = cell mult ∧ s.mem (t 16) = cell off ∧ s.mem (t 15) = cell len)
      (fun s u => u.mem = memWrite s.mem StdRam.S0 (triple mult off len)) := by
  obtain ⟨first,rest⟩ := codeAt_split code (n := 7) rfl
  obtain ⟨ld,c1⟩ := codeAt_split first (n := 3) rfl
  obtain ⟨ext,put⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨hi,lo⟩ := codeAt_split rest (n := 12) rfl
  intro f s hp ⟨a,b,c⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) ld f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_ext5FromR0 (codeAt_head ext) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitStoreAbs (by decide) put j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,mz,rz⟩ := exec_push (m := s.mem) (y := cell len)
    (by decide) rfl hi k w pw (by rw [ew,ev,eu,c]; rfl) rw'
  rw [b] at mz
  obtain ⟨r,x,hr,hx,px,mx,rx⟩ :=
    exec_push (m := s.mem) (y := prepend (Goldilocks.ofNat off) (cell len))
      (by decide) rfl lo l z pz mz rz
  rw [a] at mx
  exact ⟨r,x,by omega,by omega,px,mx,rx⟩

private def countFrame (a : Nat) := protectedRam a ∧ a ≠ t 15 ∧ a ≠ t 16

private theorem exec_count (rom : Checked prog) (code : CodeAt prog 2668 argCount) :
    exec prog pubIo tape 2668 2707 (fun s => s.mem (t 5) = cell argStart)
      (fun s u => ∃ num, num < Goldilocks.order ∧
        (Goldilocks.ofNat (argStart+num)).toNat ≤ Hop3ProdRam.maxLkpArgs ∧
        u.mem (t 16) = cell argStart ∧ u.mem (t 15) = cell num ∧
        MemAgreeOn countFrame s.mem u.mem) := by
  obtain ⟨rd,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨copy,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨copyLd,copySt⟩ := codeAt_split copy (n := 3) rfl
  obtain ⟨mov,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨load,c4⟩ := codeAt_split c3 (n := 3) rfl
  obtain ⟨add,c5⟩ := codeAt_split c4 (n := 1) rfl
  obtain ⟨store,test⟩ := codeAt_split c5 (n := 5) rfl
  intro f s hp offset run
  obtain ⟨g,u,hg,hu,pu,⟨raw,_,mu⟩,ru⟩ := Nodes.exec_scalar (by decide) rd f s hp trivial run
  let num := raw.toNat
  change u.mem = memWrite s.mem (t 15) (GoldilocksExt5.embed raw) at mu
  have val : u.mem (t 15) = cell num := by unfold num; rw [mu,memWrite_same,cell,gl_ofNat_toNat]
  have off : u.mem (t 5) = cell argStart := by rw [mu,memWrite_ne (by decide),offset]
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitLoadAbs (by decide) copyLd g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitStoreR0Abs (by decide) copySt j v pv trivial rv
  have mw : w.mem = memWrite u.mem (t 16) (cell argStart) := by rw [ew,ev,off]; rfl
  have valW : w.mem (t 15) = cell num := by rw [mw,memWrite_ne (by decide),val]
  have reg : w.r0 = Goldilocks.ofNat argStart := by rw [ew,ev,off]; rfl
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) k w pw trivial rw'
  obtain ⟨r,y,hr,hy,py,ey,ry⟩ := exec_emitLoadAbs (by decide) load l x px trivial rx
  obtain ⟨b,z,hb,hz,pz,ez,rz⟩ := exec_addR 2 (by decide) (codeAt_head add) r y py trivial ry
  obtain ⟨d,v',hd,hv',pv',ev',rv'⟩ := exec_emitStoreR0Abs (by decide) store b z pz trivial rz
  have mv' : v'.mem = memWrite w.mem StdRam.S0 (cell (argStart+num)) := by
    simp only [ev',ez,ey,ex,VmState.getReg,VmState.setReg,reg,valW,cell,
      GoldilocksExt5.embed,gl_add_ofNat_eq,Nat.add_comm num argStart]
  obtain ⟨o,q,ho,hq,pq,⟨bound,app⟩,rq⟩ :=
    exec_emitAssertLeImm rom.sub.failTrap rom.sub.assertOrd (by decide) (by decide)
      (by decide) rom.sub.cAssertU32Lt test d v' pv' trivial rv'
  rw [mv',memWrite_same] at bound
  have keep (a : Nat) (ha : protectedRam a) : q.mem a = w.mem a := by
    obtain ⟨s0,a0,a1,_⟩ := Zeros.scratch ha
    rw [app _ ⟨a0,a1⟩,mv',memWrite_ne s0]
  refine ⟨o,q,by omega,by omega,pq,⟨num,gl_toNat_lt_order _,bound,
    by rw [keep _ (Zeros.reg _),mw,memWrite_same],
    by rw [keep _ (Zeros.reg _),valW],?_⟩,rq⟩
  intro a ha
  rw [keep _ ha.1,mw,memWrite_ne ha.2.2,mu,memWrite_ne ha.2.1]

end Lookups

namespace Lookups

variable {pref len : Nat}

private def innerFrame (start stop a : Nat) :=
  protectedRam a ∧ a ≠ t 5 ∧ a ≠ t 17 ∧ a ≠ t 18 ∧
    ¬ (Hop3ProdRam.lkpArgs+start ≤ a ∧ a < Hop3ProdRam.lkpArgs+stop)

private theorem inner_reg {start stop k : Nat} (lim : k < 17) (ne : k ≠ 5) :
    innerFrame start stop (t k) := by
  refine ⟨Zeros.reg _,?_,?_,?_,?_⟩
  all_goals dsimp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.lkpArgs]; omega

private theorem inner_cm {start stop field : Nat} (small : ci < Hop3ProdRam.maxCirc)
    (lim : field < 16) : innerFrame start stop (cm ci field) := by
  unfold Hop3ProdRam.maxCirc at small
  exact ⟨Zeros.metadata _ _,(Zeros.apart _ _ (by decide)).symm,(Zeros.apart _ _ (by decide)).symm,
    (Zeros.apart _ _ (by decide)).symm,by unfold cm Hop3ProdRam.circMeta Hop3ProdRam.lkpArgs; omega⟩

private structure ArgState (m : Mem) (ci pref len i cursor : Nat) : Prop where
  index : m (t 0) = cell ci
  pref_cm : m (cm ci CmOff.LKP_PREF) = cell pref
  length : m (t 15) = cell len
  iter : m (t 17) = cell i
  num : m (t 5) = cell cursor

private theorem exec_argument (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (prefixBound : pref ≤ Hop3ProdRam.maxNodes) (bounded : cursor ≤ size) :
    exec prog pubIo tape 2772 2764 (fun s => ArgState s.mem ci pref len i cursor)
      (fun s u => ∃ j < pref, Hop3ProdRam.lkpArgs+cursor < size ∧
        u.mem (Hop3ProdRam.lkpArgs+cursor) = cell j ∧
        ArgState u.mem ci pref len (i+1) (cursor+1) ∧
        MemAgreeOn (innerFrame cursor (cursor+1)) s.mem u.mem) := by
  obtain ⟨ref,c1⟩ := codeAt_split (codeAt_append_right rom.nested) (n := 34) rfl
  obtain ⟨store,advance⟩ := codeAt_split c1 (n := 21) rfl
  intro f s hp live run
  obtain ⟨g,u,hg,hu,pu,⟨⟨j,hj,val⟩,app⟩,ru⟩ :=
    Zeros.exec_reference rom.sub small (.inr rfl) (by decide) prefixBound
      (by decide) ref f s hp ⟨live.index,live.pref_cm⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨inside,mv⟩,rv⟩ :=
    Zeros.exec_append (j := j) (by decide) le_rfl bounded (by decide) (by decide) store g u pu
      ⟨(app _ ⟨Zeros.reg _,by decide⟩).trans live.num,val⟩ ru
  have above (q : Nat) (less : q < 20) : t q ≠ Hop3ProdRam.lkpArgs+cursor := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.lkpArgs; omega
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    Messages.exec_advance (i := i) (by decide) (by decide) advance k v pv
      (by dsimp only; rw [mv,memWrite_ne (by decide),memWrite_ne (above _ (by decide)),
        app _ ⟨Zeros.reg _,by decide⟩,live.iter]) rv
  have frame : MemAgreeOn (innerFrame cursor (cursor+1)) s.mem w.mem := by
    intro a ha
    obtain ⟨p,h5,h17,h18,range⟩ := ha
    rw [mw,memWrite_ne h17,mv,memWrite_ne h5,memWrite_ne (by omega),app _ ⟨p,h18⟩]
  exact ⟨l,w,by omega,by omega,pw,⟨j,hj,inside,
    by rw [mw,memWrite_ne (above _ (by decide)).symm,mv,memWrite_ne (above _ (by decide)).symm,
      memWrite_same],
    ⟨(frame _ (inner_reg (by decide) (by decide))).trans live.index,
     (frame _ (inner_cm small (by decide))).trans live.pref_cm,
     (frame _ (inner_reg (by decide) (by decide))).trans live.length,by rw [mw,memWrite_same],
     by rw [mw,memWrite_ne (by decide),mv,memWrite_same]⟩,frame⟩,rw'⟩

private def ArgCells (m : Mem) (start pref : Nat) (xs : Array Nat) : Prop :=
  ∀ j (hj : j < xs.size), xs[j]'hj < pref ∧
    m (Hop3ProdRam.lkpArgs+start+j) = cell (xs[j]'hj)

private theorem cons_args {m : Mem} {xs : Array Nat} {head : Nat}
    (small : head < pref) (val : m (Hop3ProdRam.lkpArgs+cursor) = cell head)
    (tail : ArgCells m (cursor+1) pref xs) :
    ArgCells m cursor pref (#[head] ++ xs) := by
  intro j hj
  cases j with
  | zero =>
    rw [Array.getElem_append_left (by simp)]
    exact ⟨small,val⟩
  | succ j =>
    simp only [Array.size_append,Array.size_singleton] at hj
    rw [Array.getElem_append_right (by simp)]
    simp only [Array.size_singleton,Nat.add_sub_cancel]
    rw [show Hop3ProdRam.lkpArgs+cursor+(j+1) = Hop3ProdRam.lkpArgs+(cursor+1)+j by omega]
    exact tail j (by omega)

private theorem exec_args (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (limit : pref ≤ Hop3ProdRam.maxNodes) (ord : len < Goldilocks.order)
    (remaining : Nat) (eq : i+remaining = len) (bounded : cursor ≤ size) :
    exec prog pubIo tape 2764 2837 (fun s => ArgState s.mem ci pref len i cursor)
      (fun s u => ∃ xs, cursor+remaining ≤ size ∧ u.mem (t 5) = cell (cursor+remaining) ∧
        xs.size = remaining ∧ ArgCells u.mem cursor pref xs ∧
        MemAgreeOn (innerFrame cursor (cursor+remaining)) s.mem u.mem) := by
  have branch := codeAt_append_left rom.nested
  induction remaining generalizing i cursor with
  | zero =>
    intro f s hp live run
    have done : i = len := eq
    subst i
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := len) (n := len) (by decide) (by decide) (by decide)
        branch le_rfl ord f s hp ⟨live.iter,live.length⟩ run
    rw [ite_eq_left rfl] at pu
    exact ⟨g,u,hg,hu,pu,⟨#[],bounded,by rw [mu]; exact live.num,
      rfl,fun j hj => by simp at hj,by rw [mu]; exact memAgreeOn_refl⟩,ru⟩
  | succ r ih =>
    intro f s hp live run
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := i) (n := len) (by decide) (by decide) (by decide)
        branch (by omega) ord f s hp ⟨live.iter,live.length⟩ run
    rw [ite_eq_right (show i ≠ len by omega)] at pu
    obtain ⟨k,v,hk,hv,pv,⟨j,hj,inside,val,next,app⟩,rv⟩ :=
      exec_argument (len := len) (i := i) rom small limit bounded g u pu
        (by dsimp only; rw [mu]; exact live) ru
    obtain ⟨l,w,hl,hw,pw,⟨xs,space,num,length,cells,app'⟩,rw'⟩ :=
      ih (i := i+1) (cursor := cursor+1) (by omega) (by omega) k v pv next rv
    have addr : innerFrame (cursor+1) (cursor+1+r) (Hop3ProdRam.lkpArgs+cursor) := by
      unfold innerFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.lkpArgs StdRam.APP_BASE
      omega
    have same : cursor+1+r = cursor+(r+1) := by omega
    rw [same] at space num
    rw [mu] at app
    refine ⟨l,w,by omega,by omega,pw,⟨#[j] ++ xs,space,num,
      by rw [Array.size_append,Array.size_singleton,length]; omega,
      cons_args hj ((app' _ addr).trans val) cells,?_⟩,rw'⟩
    intro a ha
    obtain ⟨p,ne,h17,h18,range⟩ := ha
    rw [app' _ ⟨p,ne,h17,h18,by omega⟩,app _ ⟨p,ne,h17,h18,by omega⟩]

end Lookups

namespace Lookups

variable {pref mult len argStart : Nat}

private def writeFrame (cursor a : Nat) :=
  protectedRam a ∧ a ≠ t 4 ∧ a ≠ t 17 ∧ a ≠ Hop3ProdRam.lkpMeta+cursor

private theorem write_slot {k : Nat} (range : k < 17) (ne : k ≠ 4) : writeFrame cursor (t k) := by
  refine ⟨Zeros.reg _,?_,?_,?_⟩
  all_goals dsimp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.lkpMeta]; omega

private theorem exec_write (bounded : cursor ≤ size)
    (code : CodeAt prog 2707 (pack ++ (emitStoreIdxFrom Hop3ProdRam.lkpMeta (t 4) StdRam.S0 ++
      (Zeros.inc (t 4) ++ Zeros.init (t 17))))) :
    exec prog pubIo tape 2707 2764
      (fun s => s.mem (t 4) = cell cursor ∧ s.mem (t 14) = cell mult ∧
        s.mem (t 16) = cell argStart ∧ s.mem (t 15) = cell len)
      (fun s u => Hop3ProdRam.lkpMeta+cursor < size ∧
        u.mem (Hop3ProdRam.lkpMeta+cursor) = triple mult argStart len ∧
        u.mem (t 4) = cell (cursor+1) ∧ u.mem (t 17) = cell 0 ∧
        MemAgreeOn (writeFrame cursor) s.mem u.mem) := by
  obtain ⟨body,c1⟩ := codeAt_split code (n := 31) rfl
  obtain ⟨store,c2⟩ := codeAt_split c1 (n := 11) rfl
  obtain ⟨inc,start⟩ := codeAt_split c2 (n := 9) rfl
  intro f s hp ⟨index,values⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_pack (mult := mult) (off := argStart) (len := len) body f s hp values run
  have addr : (u.mem (t 4)).c0.toNat + Hop3ProdRam.lkpMeta = Hop3ProdRam.lkpMeta+cursor := by
    rw [mu,memWrite_ne (by decide),index]
    change (Goldilocks.ofNat cursor).toNat+_ = _
    rw [gl_toNat_ofNat_of_lt (bounded.trans_lt (by decide)),Nat.add_comm]
  obtain ⟨j,v,hj,hv,pv,⟨inside,mv,_⟩,rv⟩ :=
    exec_emitStoreIdxFrom (by decide) (by decide) store g u pu
      (by dsimp only; rw [addr]
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_left bounded _) (by decide)) ru
  rw [addr] at inside mv
  have above (q : Nat) (h : q < 20) : t q ≠ Hop3ProdRam.lkpMeta+cursor := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.lkpMeta; omega
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    Initialize.exec_inc (v := cursor) (by decide) inc j v pv
      (by dsimp only; rw [mv,memWrite_ne (above _ (by decide)),mu,memWrite_ne (by decide),index]) rv
  obtain ⟨r,z,hr,hz,pz,⟨mz,_⟩,rz⟩ :=
    Initialize.exec_set (a := t 17) (v := 0) (by decide) start l w pw trivial rw'
  refine ⟨r,z,by omega,by omega,pz,⟨inside,?_,?_,by rw [mz,memWrite_same],?_⟩,rz⟩
  · rw [mz,memWrite_ne (above _ (by decide)).symm,mw,memWrite_ne (above _ (by decide)).symm,
      mv,memWrite_same,mu,memWrite_same]
  · rw [mz,memWrite_ne (by decide),mw,memWrite_same]
  · intro a ha
    obtain ⟨p,h4,h17,row⟩ := ha
    rw [mz,memWrite_ne h17,mw,memWrite_ne h4,mv,memWrite_ne row,mu,memWrite_ne (Zeros.scratch p).1]

private def rowFrame (cursor a : Nat) :=
  writeFrame cursor a ∧ a ≠ t 14 ∧ a ≠ t 15 ∧ a ≠ t 16

private theorem row_slot {k : Nat} (range : k < 14) (ne : k ≠ 4) : rowFrame cursor (t k) := by
  refine ⟨write_slot (by omega) ne,?_,?_,?_⟩
  all_goals unfold t Hop3ProdRam.t; omega

private theorem row_cm (small : ci < Hop3ProdRam.maxCirc) :
    rowFrame cursor (cm ci CmOff.LKP_PREF) := by
  unfold Hop3ProdRam.maxCirc at small
  refine ⟨⟨Zeros.metadata _ _,(Zeros.apart _ _ (by decide)).symm,(Zeros.apart _ _ (by decide)).symm,?_⟩,
    (Zeros.apart _ _ (by decide)).symm,(Zeros.apart _ _ (by decide)).symm,(Zeros.apart _ _ (by decide)).symm⟩
  unfold cm Hop3ProdRam.circMeta CmOff.LKP_PREF Hop3ProdRam.lkpMeta
  omega

private theorem exec_row (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (limit : pref ≤ Hop3ProdRam.maxNodes) (bounded : cursor ≤ size) :
    exec prog pubIo tape 2634 2764
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci CmOff.LKP_PREF) = cell pref ∧
        s.mem (t 4) = cell cursor ∧ s.mem (t 5) = cell argStart)
      (fun s u => ∃ mult < pref, ∃ len, len < Goldilocks.order ∧
        (Goldilocks.ofNat (argStart+len)).toNat ≤ Hop3ProdRam.maxLkpArgs ∧
        Hop3ProdRam.lkpMeta+cursor < size ∧
        u.mem (Hop3ProdRam.lkpMeta+cursor) = triple mult argStart len ∧
        u.mem (t 4) = cell (cursor+1) ∧ ArgState u.mem ci pref len 0 argStart ∧
        MemAgreeOn (rowFrame cursor) s.mem u.mem) := by
  obtain ⟨first,rest⟩ := codeAt_split rom.body (n := 34) rfl
  obtain ⟨count,write⟩ := codeAt_split rest (n := 39) rfl
  intro f s hp ⟨idx,plen,pos,off⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨⟨j,hj,mult⟩,app⟩,ru⟩ :=
    Zeros.exec_reference rom.sub small (.inl rfl) (by decide) limit (by decide) first
      f s hp ⟨idx,plen⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨num,ord,bound,val,len,keep⟩,rv⟩ :=
    exec_count (argStart := argStart) rom count g u pu
      ((app _ ⟨Zeros.reg _,by decide⟩).trans off) ru
  obtain ⟨l,w,hl,hw,pw,⟨inside,stored,advance,zero,kept⟩,rw'⟩ :=
    exec_write (argStart := argStart) (mult := j) (len := num) bounded write k v pv
      ⟨by rw [keep _ ⟨Zeros.reg _,by decide⟩,app _ ⟨Zeros.reg _,by decide⟩,pos],
       by rw [keep _ ⟨Zeros.reg _,by decide⟩,mult],val,len⟩ rv
  have frame : MemAgreeOn (rowFrame cursor) s.mem w.mem := by
    intro a ha
    obtain ⟨pr,h14,h15,h16⟩ := ha
    rw [kept _ pr,keep _ ⟨pr.1,h15,h16⟩,app _ ⟨pr.1,h14⟩]
  exact ⟨l,w,by omega,by omega,pw,⟨j,hj,num,ord,bound,inside,stored,advance,
    ⟨(frame _ (row_slot (by decide) (by decide))).trans idx,(frame _ (row_cm small)).trans plen,
      (kept _ (write_slot (by decide) (by decide))).trans len,zero,
      (frame _ (row_slot (by decide) (by decide))).trans off⟩,frame⟩,rw'⟩

end Lookups

namespace Lookups

variable {pref len argStart : Nat}

private def loopFrame (start stop argStart argStop a : Nat) :=
  protectedRam a ∧ a ≠ t 4 ∧ a ≠ t 5 ∧ a ≠ t 12 ∧ ¬ (t 14 ≤ a ∧ a ≤ t 18) ∧
  ¬ (Hop3ProdRam.lkpMeta+start ≤ a ∧ a < Hop3ProdRam.lkpMeta+stop) ∧
  ¬ (Hop3ProdRam.lkpArgs+argStart ≤ a ∧ a < Hop3ProdRam.lkpArgs+argStop)

private def ValidRow (m : Mem) (cursor argStart pref : Nat) (l : Lookup) : Prop :=
  l.multiplicity < pref ∧
  m (Hop3ProdRam.lkpMeta+cursor) = triple l.multiplicity argStart l.args.size ∧
  ArgCells m argStart pref l.args

private structure State (m : Mem) (ci pref len i cursor argStart : Nat) : Prop where
  index : m (t 0) = cell ci
  pref_cm : m (cm ci CmOff.LKP_PREF) = cell pref
  length : m (t 10) = cell len
  iter : m (t 12) = cell i
  num : m (t 4) = cell cursor
  offset : m (t 5) = cell argStart

private theorem exec_step (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (limit : pref ≤ Hop3ProdRam.maxNodes) (bounded : cursor ≤ size)
    (room : argStart ≤ Hop3ProdRam.maxLkpArgs) :
    exec prog pubIo tape 2634 2626 (fun s => State s.mem ci pref len i cursor argStart)
      (fun s u => ∃ l : Lookup, Hop3ProdRam.lkpMeta+cursor < size ∧
        argStart+l.args.size ≤ Hop3ProdRam.maxLkpArgs ∧
        State u.mem ci pref len (i+1) (cursor+1) (argStart+l.args.size) ∧
        (cursor < Hop3ProdRam.maxLookups → ValidRow u.mem cursor argStart pref l) ∧
        MemAgreeOn (loopFrame cursor (cursor+1) argStart (argStart+l.args.size)) s.mem u.mem) := by
  intro f s hp live run
  obtain ⟨g,u,hg,hu,pu,⟨j,hj,n,ord,bound,inside,stored,next,initial,app⟩,ru⟩ :=
    exec_row (argStart := argStart) rom small limit bounded f s hp
      ⟨live.index,live.pref_cm,live.num,live.offset⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨xs,space,off,sz,cells,keep⟩,rv⟩ :=
    exec_args (i := 0) (cursor := argStart) rom small limit ord n
      (Nat.zero_add _) (room.trans (by decide)) g u pu initial ru
  have complete := Zeros.ordinary _ _ _ space bound
  subst n
  obtain ⟨r,w,hr,hw,pw,mw,rw'⟩ :=
    Messages.exec_advance (i := i) (by decide) (by decide) rom.next k v pv
      (by dsimp only; rw [keep _ (inner_reg (by decide) (by decide)),
          app _ (row_slot (by decide) (by decide)),live.iter]) rv
  refine ⟨r,w,by omega,by omega,pw,⟨⟨j,xs⟩,inside,complete,?_,?_,?_⟩,rw'⟩
  · refine ⟨?_,?_,?_,by rw [mw,memWrite_same],?_,by rw [mw,memWrite_ne (by decide),off]⟩
    · rw [mw,memWrite_ne (by decide),keep _ (inner_reg (by decide) (by decide)),initial.index]
    · rw [mw,memWrite_ne (Zeros.apart _ _ (by decide)).symm,keep _ (inner_cm small (by decide)),
        initial.pref_cm]
    · rw [mw,memWrite_ne (by decide),keep _ (inner_reg (by decide) (by decide)),
        app _ (row_slot (by decide) (by decide)),live.length]
    · rw [mw,memWrite_ne (by decide),keep _ (inner_reg (by decide) (by decide)),next]
  · intro good
    have save : innerFrame argStart (argStart+xs.size) (Hop3ProdRam.lkpMeta+cursor) := by
      unfold Hop3ProdRam.maxLookups at good
      unfold innerFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase
        Hop3ProdRam.lkpMeta Hop3ProdRam.lkpArgs StdRam.APP_BASE
      omega
    refine ⟨hj,?_,?_⟩
    · change w.mem (Hop3ProdRam.lkpMeta+cursor) = triple j argStart xs.size
      rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.lkpMeta; omega),
        keep _ save,stored]
    · intro a ha
      rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.lkpArgs; omega)]
      exact cells a ha
  · intro a ha
    obtain ⟨p,n4,n5,n12,temp,noRow,noArg⟩ := ha
    unfold t Hop3ProdRam.t at temp
    have ne (j : Nat) (lo : 14 ≤ j) (hi : j ≤ 18) : a ≠ t j := by unfold t Hop3ProdRam.t; omega
    rw [mw,memWrite_ne n12,keep _ ⟨p,n5,ne _ (by decide) (by decide),ne _ (by decide) (by decide),noArg⟩,
      app _ ⟨⟨p,n4,ne _ (by decide) (by decide),by omega⟩,ne _ (by decide) (by decide),
        ne _ (by decide) (by decide),ne _ (by decide) (by decide)⟩]

/-- Each recorded row references only arguments allocated in the current
range. Both multiplicity and arguments lie in the lookup prefix. -/
def Cells (m : Nat → GoldilocksExt5) (start first last pref : Nat) (ls : Array Lookup) : Prop :=
  ∀ j (hj : j < ls.size),
    ∃ off, first ≤ off ∧ off+(ls[j]'hj).args.size ≤ last ∧
      ValidRow m (start+j) off pref (ls[j]'hj)

private theorem retain_row {m n : Mem} {l : Lookup} {stop last : Nat}
    (valid : ValidRow m cursor argStart pref l) (span : stop ≤ Hop3ProdRam.maxLookups)
    (bounded : cursor < stop)
    (app : MemAgreeOn (loopFrame (cursor+1) stop (argStart+l.args.size) last) m n) :
    ValidRow n cursor argStart pref l := by
  unfold Hop3ProdRam.maxLookups at span
  refine ⟨valid.1,?_,?_⟩
  · rw [app _ (by
      unfold loopFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase
        Hop3ProdRam.lkpMeta Hop3ProdRam.lkpArgs StdRam.APP_BASE
      omega),valid.2.1]
  · intro j hj
    rw [app _ (by
      unfold loopFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase
        Hop3ProdRam.lkpMeta Hop3ProdRam.lkpArgs StdRam.APP_BASE
      omega)]
    exact valid.2.2 _ hj

private theorem cons_rows {m : Mem} {l : Lookup} {ls : Array Lookup} {last : Nat}
    (valid : ValidRow m cursor argStart pref l) (bound : argStart+l.args.size ≤ last)
    (cells : Cells m (cursor+1) (argStart+l.args.size) last pref ls) :
    Cells m cursor argStart last pref (#[l] ++ ls) := by
  intro j hj
  cases j with
  | zero =>
    rw [Array.getElem_append_left (by simp)]
    exact ⟨argStart,le_rfl,bound,valid⟩
  | succ j =>
    simp only [Array.size_append,Array.size_singleton] at hj
    rw [Array.getElem_append_right (by simp)]
    simp only [Array.size_singleton,Nat.add_sub_cancel]
    rw [show cursor+(j+1) = cursor+1+j by omega]
    obtain ⟨off,le,hi,row⟩ := cells j (by omega)
    exact ⟨off,by omega,hi,row⟩

end Lookups

namespace Lookups

variable {pref len argStart : Nat}

/-- The row table ends immediately before the argument array. Delay the
row-preservation claim until the completed cursor is known to be within
the row table. This avoids assuming that a field addition did not wrap. -/
private theorem exec_loop (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (limit : pref ≤ Hop3ProdRam.maxNodes) (ord : len < Goldilocks.order)
    (remaining : Nat) (eq : i+remaining = len) (bounded : cursor ≤ size)
    (room : argStart ≤ Hop3ProdRam.maxLkpArgs) :
    exec prog pubIo tape 2626 2847 (fun s => State s.mem ci pref len i cursor argStart)
      (fun s u => ∃ ls last, argStart ≤ last ∧ last ≤ Hop3ProdRam.maxLkpArgs ∧
        cursor+remaining ≤ size ∧ State u.mem ci pref len len (cursor+remaining) last ∧
        ls.size = remaining ∧ (cursor+remaining ≤ Hop3ProdRam.maxLookups →
          Cells u.mem cursor argStart last pref ls) ∧
        MemAgreeOn (loopFrame cursor (cursor+remaining) argStart last) s.mem u.mem) := by
  induction remaining generalizing i cursor argStart with
  | zero =>
    intro f s hp live run
    have done : i = len := eq
    subst i
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := len) (n := len) (by decide) (by decide) (by decide)
        rom.branch le_rfl ord f s hp ⟨live.iter,live.length⟩ run
    rw [ite_eq_left rfl] at pu
    exact ⟨g,u,hg,hu,pu,⟨#[],argStart,le_rfl,room,bounded,by rw [mu]; exact live,
      rfl,fun _ j hj => by simp at hj,by rw [mu]; exact memAgreeOn_refl⟩,ru⟩
  | succ r ih =>
    intro f s hp live run
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := i) (n := len) (by decide) (by decide) (by decide)
        rom.branch (by omega) ord f s hp ⟨live.iter,live.length⟩ run
    rw [ite_eq_right (show i ≠ len by omega)] at pu
    obtain ⟨k,v,hk,hv,pv,⟨l,inside,room',next,first,app⟩,rv⟩ :=
      exec_step (len := len) (i := i) rom small limit bounded room g u pu
        (by dsimp only; rw [mu]; exact live) ru
    obtain ⟨o,w,ho,hw,pw,⟨ls,last,le,hi,space,final,length,cells,app'⟩,rw'⟩ :=
      ih (i := i+1) (cursor := cursor+1) (argStart := argStart+l.args.size)
        (by omega) (by omega) room' k v pv next rv
    have same : cursor+1+r = cursor+(r+1) := by omega
    rw [same] at space final
    rw [mu] at app
    refine ⟨o,w,by omega,by omega,pw,⟨#[l] ++ ls,last,by omega,hi,space,final,
      by rw [Array.size_append,Array.size_singleton,length]; omega,?_,?_⟩,rw'⟩
    · intro fit
      exact cons_rows (retain_row (first (by omega)) (by omega) (by omega) app')
        le (cells (by omega))
    · intro a ha
      obtain ⟨p,n4,n5,n12,temp,noRow,noArg⟩ := ha
      rw [app' _ ⟨p,n4,n5,n12,temp,by omega,by omega⟩,
        app _ ⟨p,n4,n5,n12,temp,by omega,by omega⟩]

private theorem meta_slot {field start stop first last : Nat} (small : ci < Hop3ProdRam.maxCirc)
    (lim : field < 16) : loopFrame start stop first last (cm ci field) := by
  unfold Hop3ProdRam.maxCirc at small
  unfold loopFrame protectedRam cm t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta
    Hop3ProdRam.lkpMeta Hop3ProdRam.lkpArgs StdRam.APP_BASE
  omega

def frame (ci start stop first last a : Nat) :=
  Zeros.headerFrame ci CmOff.LKP_OFF CmOff.LKP_LEN a ∧ loopFrame start stop first last a

/-- The lookup records, prefix checks and both allocation cursors at
the start of the width computation. -/
structure Done (m : Nat → GoldilocksExt5) (ci start first last pref : Nat) (ls : Array Lookup) : Prop where
  span : start+ls.size ≤ Hop3ProdRam.maxLookups
  args_le : last ≤ Hop3ProdRam.maxLkpArgs
  offset : m (cm ci CmOff.LKP_OFF) = cell start
  length : m (cm ci CmOff.LKP_LEN) = cell ls.size
  len_tmp : m (t 10) = cell ls.size
  cursor : m (t 4) = cell (start+ls.size)
  arguments : m (t 5) = cell last
  cells : Cells m start first last pref ls

/-- Each table entry satisfies the representation used for key hashing. -/
theorem Done.lookup_ok {m : Nat → GoldilocksExt5} {start first last : Nat} {ls : Array Lookup}
    (table : Done m ci start first last pref ls) (lim : pref ≤ Hop3ProdRam.maxNodes)
    (j : Nat) (hj : j < ls.size) :
    LookupCellOk m (m (Hop3ProdRam.lkpMeta+start+j)) ls[j] := by
  obtain ⟨off,_,bound,mult,stored,values⟩ := table.cells j hj
  rw [← Nat.add_assoc] at stored
  unfold LookupCellOk
  rw [stored]
  refine ⟨off,bound.trans table.args_le,mult.trans_le lim,rfl,rfl,rfl,?_⟩
  intro k hk
  obtain ⟨small,eq⟩ := values k hk
  exact ⟨small.trans_le lim,eq⟩

end Lookups

open Lookups

/-- Execute both lookup loops, including a zero-row table or empty argument
slices. The argument count and row count are each bounded by actual stores
before discharging their modular capacity checks. -/
theorem ProductionRom.decode_lookups {pref argStart : Nat}
    (ok : ProductionRom.checkLookups prog = true)
    (small : ci < Hop3ProdRam.maxCirc) (limit : pref ≤ Hop3ProdRam.maxNodes)
    (initial : cursor ≤ Hop3ProdRam.maxLookups) (room : argStart ≤ Hop3ProdRam.maxLkpArgs) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 2562 2847
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci CmOff.LKP_PREF) = cell pref ∧
        s.mem (t 4) = cell cursor ∧ s.mem (t 5) = cell argStart)
      (fun s u => ∃ ls last, argStart ≤ last ∧ Lookups.Done u.mem ci cursor argStart last pref ls ∧
        MemAgreeOn (Lookups.frame ci cursor (cursor+ls.size) argStart last) s.mem u.mem) := by
  have rom := Lookups.checked ok
  intro f s hp ⟨index,prefixLen,num,off⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨len,ord,bound,_,first,last,n,iter,app⟩,ru⟩ :=
    Zeros.exec_header (cursor := cursor) rom.sub small (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rom.opening f s hp ⟨index,num⟩ run
  have low (k : Nat) (hk : k < 10) : Zeros.headerFrame ci CmOff.LKP_OFF CmOff.LKP_LEN (t k) :=
    ⟨Zeros.reg _,Zeros.apart _ _ (by omega),Zeros.apart _ _ (by omega),
      by unfold t Zeros.t Hop3ProdRam.t; omega,by unfold t Zeros.t Hop3ProdRam.t; omega⟩
  have cmOk : Zeros.headerFrame ci CmOff.LKP_OFF CmOff.LKP_LEN (cm ci CmOff.LKP_PREF) :=
    ⟨Zeros.metadata _ _,by unfold Zeros.cm cm CmOff.LKP_PREF CmOff.LKP_OFF; omega,
      by unfold Zeros.cm cm CmOff.LKP_PREF CmOff.LKP_LEN; omega,
      (Zeros.apart _ _ (by decide)).symm,(Zeros.apart _ _ (by decide)).symm⟩
  obtain ⟨j,v,hj,hv,pv,⟨ls,endArg,le,cap,space,final,sz,cells,keep⟩,rv⟩ :=
    exec_loop (i := 0) (cursor := cursor) rom small limit ord len
      (Nat.zero_add _) (initial.trans (by decide)) room g u pu
      ⟨(app _ (low _ (by decide))).trans index,(app _ cmOk).trans prefixLen,n,iter,
       (app _ (low _ (by decide))).trans num,(app _ (low _ (by decide))).trans off⟩ ru
  have fit := Zeros.ordinary cursor len _ space bound
  subst len
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨ls,endArg,le,
    ⟨fit,cap,(keep _ (meta_slot small (by decide))).trans first,
      (keep _ (meta_slot small (by decide))).trans last,final.length,final.num,final.offset,cells fit⟩,
    fun a ha => (keep _ ha.2).trans (app _ ha.1)⟩,rv⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lookups.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.Done.lookup_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lookups.Done.lookup_ok

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_lookups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_lookups

end Cryptix.CertiWHIR.Exec.Hop3Rom

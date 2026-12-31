import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Lookups

/-! # Hop 3 Phase 1 lookup width and stage-two column scan

The repeated-subtraction loop computes the number of lookup groups.
The following width check and scan discharge the outstanding column
bounds from the typed node parser.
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
open private Nodes.copy Nodes.set Nodes.degree
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Messages.advance Messages.exec_advance
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Zeros.read Zeros.exec_read Zeros.scratch Zeros.reg Zeros.metadata Zeros.apart
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Zeros
open private Entry.checked Entry.Checked from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {pc ci i count cursor group len width : Nat}

namespace Widths

private abbrev t := Hop3ProdRam.t
private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev cm (ci off : Nat) := Hop3ProdRam.circMeta+16*ci+off
private abbrev size := hop3Cdhz25ProdConfig.memSize
private abbrev exec (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) :=
  ExecLeadsP prog pubIo size tape

private def openCode := Nodes.set 1 (t 11) ++ (emitLoadAbs (t 10) ++ emitBeqImm 0 2925)
private def initial := [insSubi 1] ++ (emitStoreR0Abs StdRam.S0 ++
  (Zeros.read CmOff.LKP_GSIZE ++ emitStoreR0Abs StdRam.S1))

private def test := Nodes.copy StdRam.S0 Ram.ARG0 ++ (Nodes.copy StdRam.S1 Ram.ARG1 ++
  ([insJal pcs.u32LtBoolPc] ++ (emitLoadAbs Ram.RET0 ++ emitBneImmSkip 0 2925 2902)))

private def subtract := emitLoadAbs StdRam.S1 ++ ([insMovFromR0 2] ++
  (emitLoadAbs StdRam.S0 ++ ([insSubR 2] ++ emitStoreR0Abs StdRam.S0)))

private def iterate := subtract ++ Messages.advance (t 11) 2877

private def multiply := emitLoadAbs (t 11) ++ ([insScaleR0 5 0] ++
  (emitStoreR0Abs (t 14) ++ (emitAssertLeImm pcs.assertU32LtPc (t 14) Hop3ProdRam.maxWidth ++
    Nodes.set 0 (t 12))))

private def guardCode := Zeros.read CmOff.NODE_LEN ++
  ([insMovFromR0 2] ++ (emitLoadAbs (t 12) ++ [insBeq 2 3022]))

private def fetch := emitLoadAbs (t 1) ++ ([insMovFromR0 2] ++
  (emitLoadAbs (t 12) ++ [insAddR 2,insAddi Hop3ProdRam.nodeMeta,insMovFromR0 1,
    insLoadMem 0,insExt5GetLimb 0]))

private def branch := emitBneImmSkip 1 3012 2983 ++
  ([insExt5GetLimb 1] ++ emitBneImmSkip 2 3012 2989)

private def compareCode := [insExt5GetLimb 3] ++
  (emitStoreR0Abs StdRam.S0 ++ emitAssertLtAddr pcs.assertU32LtPc StdRam.S0 (t 14))

def main := openCode ++ (initial ++ (test ++ (iterate ++ (multiply ++
  (guardCode ++ (fetch ++ (branch ++ (compareCode ++ Messages.advance (t 12) 2955))))))))

theorem main_length : main.length = 175 := by rfl

end Widths

def ProductionRom.checkWidths (prog : Array VmInstr) : Bool :=
  ProductionRom.checkLookups prog && checkAt prog 2847 Widths.main

namespace Widths

private structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3Phase1ParseSubsCode prog pcs
  start : CodeAt prog 2847 openCode
  init : CodeAt prog 2860 initial
  check : CodeAt prog 2877 test
  advance : CodeAt prog 2902 iterate
  times : CodeAt prog 2925 multiply
  guardAt : CodeAt prog 2955 guardCode
  read : CodeAt prog 2966 fetch
  varTest : CodeAt prog 2978 branch
  col : CodeAt prog 2989 compareCode
  next : CodeAt prog 3012 (Messages.advance (t 12) 2955)

private theorem checked (ok : ProductionRom.checkWidths prog = true) : Checked prog := by
  simp only [ProductionRom.checkWidths,ProductionRom.checkLookups,ProductionRom.checkZeros,
    ProductionRom.checkNodes,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨entry,_⟩,_⟩,_⟩,code⟩ := ok
  obtain ⟨sub,_,_,_,_,_⟩ := Entry.checked entry
  obtain ⟨a0,c1⟩ := codeAt_split (checkAt_iff.mp code) (n := 13) rfl
  obtain ⟨a1,c2⟩ := codeAt_split c1 (n := 17) rfl
  obtain ⟨a2,c3⟩ := codeAt_split c2 (n := 25) rfl
  obtain ⟨a3,c4⟩ := codeAt_split c3 (n := 23) rfl
  obtain ⟨a4,c5⟩ := codeAt_split c4 (n := 30) rfl
  obtain ⟨a5,c6⟩ := codeAt_split c5 (n := 11) rfl
  obtain ⟨a6,c7⟩ := codeAt_split c6 (n := 12) rfl
  obtain ⟨a7,c8⟩ := codeAt_split c7 (n := 11) rfl
  obtain ⟨a8,a9⟩ := codeAt_split c8 (n := 23) rfl
  exact ⟨sub,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩

end Widths

namespace Widths

variable {rem q : Nat}

private def divFrame (a : Nat) := protectedRam a ∧ a ≠ t 11

private theorem exec_test (rom : Checked prog)
    (small : rem < 1024) (small' : group < 1024) :
    exec prog pubIo tape 2877 (if rem < group then 2925 else 2902)
      (fun s => s.mem StdRam.S0 = cell rem ∧ s.mem StdRam.S1 = cell group)
      (fun s u => MemAgreeOn (fun a => protectedRam a ∨ a = StdRam.S0 ∨ a = StdRam.S1) s.mem u.mem) := by
  obtain ⟨a,c1⟩ := codeAt_split rom.check (n := 8) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨jal,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨load,c4⟩ := codeAt_split c3 (n := 3) rfl
  intro f s hp ⟨prev,deg⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := Initialize.exec_copy (by decide) (by decide) a f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ := Initialize.exec_copy (by decide) (by decide) b g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_jal (target := pcs.u32LtBoolPc) (by decide) (codeAt_head jal) j v pv trivial rv
  have mw : w.mem = v.mem := by rw [ew]
  have first : (w.mem Ram.ARG0).c0.toNat = rem := by
    rw [mw,mv,memWrite_ne (by decide),mu,memWrite_same,prev]
    exact gl_toNat_ofNat_of_lt (small.trans (by decide))
  have second : (w.mem Ram.ARG1).c0.toNat = group := by
    rw [mw,mv,memWrite_same,mu,memWrite_ne (by decide),deg]
    exact gl_toNat_ofNat_of_lt (small'.trans (by decide))
  obtain ⟨l,z,hl,hz,pz,⟨mz,_⟩,rz⟩ :=
    exec_subH3U32LtBool (retPc := 2894) (by decide) (by decide) rom.sub.cU32LtBool k w pw
      ⟨by rw [ew],by rw [first]; omega,by rw [second]; omega⟩ rw'
  rw [first,second] at mz
  obtain ⟨r,x,hr,hx,px,ex,rx⟩ := exec_emitLoadAbs (by decide) load l z pz trivial rz
  obtain ⟨j',y,hj',hy,ry,jump⟩ :=
    exec_emitBneImmSkip_split (val := 0) (target := 2925) (by decide) (by decide) c4 px rx
  have same : MemAgreeOn (fun a => protectedRam a ∨ a = StdRam.S0 ∨ a = StdRam.S1) s.mem x.mem := by
    intro a ha
    unfold protectedRam StdRam.APP_BASE Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP StdRam.S0 StdRam.S1 at ha
    have mx : x.mem = z.mem := by rw [ex]
    rw [mx,mz,memWrite_ne (by unfold Ram.RET0; omega),mw,mv,
      memWrite_ne (by unfold Ram.ARG1; omega),mu,memWrite_ne (by unfold Ram.ARG0; omega)]
  have val : x.r0 = Goldilocks.ofNat (if rem < group then 1 else 0) := by
    rw [ex,mz,memWrite_same]; rfl
  rcases jump with ⟨eq,ey⟩|⟨ne,ey⟩
  · have stop : ¬ rem < group := by
      intro lt
      rw [val,ite_eq_left lt] at eq
      exact (by decide : Goldilocks.ofNat 1 ≠ Goldilocks.ofNat 0) eq
    exact ⟨j',y,by omega,by omega,by rw [ite_eq_right stop,ey],by rw [ey]; exact same,ry⟩
  · have stop : rem < group := by
      by_contra bad
      exact ne (by rw [val,ite_eq_right bad])
    exact ⟨j',y,by omega,by omega,by rw [ite_eq_left stop,ey],by rw [ey]; exact same,ry⟩

private theorem sub_nat (small : rem < Goldilocks.order) (le : group ≤ rem) :
    (Goldilocks.ofNat rem).sub (Goldilocks.ofNat group) = Goldilocks.ofNat (rem-group) := by
  apply gl_eq_of_toNat_eq
  have hi := gl_toNat_ofNat_of_lt small
  have lo := gl_toNat_ofNat_of_lt (le.trans_lt small)
  rw [gl_sub_toNat_of_le (by rw [hi,lo]; exact le),hi,lo,
    gl_toNat_ofNat_of_lt (by omega)]

private theorem exec_subtract (rom : Checked prog)
    (small : rem < 1024) (le : group ≤ rem) :
    exec prog pubIo tape 2902 2877
      (fun s => s.mem StdRam.S0 = cell rem ∧ s.mem StdRam.S1 = cell group ∧ s.mem (t 11) = cell q)
      (fun s u => u.mem = memWrite (memWrite s.mem StdRam.S0 (cell (rem-group))) (t 11) (cell (q+1))) := by
  obtain ⟨body,inc⟩ := codeAt_split rom.advance (n := 13) rfl
  obtain ⟨ld,c1⟩ := codeAt_split body (n := 3) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨rd,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨sub,store⟩ := codeAt_split c3 (n := 1) rfl
  intro f s hp ⟨first,second,num⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) ld f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) rd j v pv trivial rv
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ :=
    exec_subR 2 (by decide) (codeAt_head sub) k w pw trivial rw'
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ := exec_emitStoreR0Abs (by decide) store l x px trivial rx
  have mz : z.mem = memWrite s.mem StdRam.S0 (cell (rem-group)) := by
    simp only [ez,ex,ew,ev,eu,VmState.getReg,VmState.setReg,first,second,cell,GoldilocksExt5.embed,
      sub_nat (small.trans (by decide)) le]
  obtain ⟨a,y,ha,hy,py,my,ry⟩ :=
    Messages.exec_advance (i := q) (by decide) (by decide) inc r z pz
      (by dsimp only; rw [mz,memWrite_ne (by decide),num]) rz
  rw [mz] at my
  exact ⟨a,y,by omega,by omega,py,my,ry⟩

private theorem exec_div (rom : Checked prog) (pos : 1 ≤ group) (lim : group ≤ 8)
    (small : rem < 1024) :
    exec prog pubIo tape 2877 2925
      (fun s => s.mem StdRam.S0 = cell rem ∧ s.mem StdRam.S1 = cell group ∧ s.mem (t 11) = cell q)
      (fun s u => u.mem (t 11) = cell (q + rem/group) ∧ MemAgreeOn divFrame s.mem u.mem) := by
  induction rem using Nat.strongRecOn generalizing q with
  | ind rem ih =>
    intro f s hp ⟨first,second,num⟩ run
    obtain ⟨g,u,hg,hu,pu,app,ru⟩ :=
      exec_test (group := group) rom small (by omega) f s hp ⟨first,second⟩ run
    by_cases stop : rem < group
    · rw [ite_eq_left stop] at pu
      exact ⟨g,u,hg,hu,pu,⟨by rw [Nat.div_eq_of_lt stop,Nat.add_zero,
        app _ (.inl (Zeros.reg _)),num],fun a ha => app _ (.inl ha.1)⟩,ru⟩
    · rw [ite_eq_right stop] at pu
      obtain ⟨j,v,hj,hv,pv,mv,rv⟩ :=
        exec_subtract (q := q) rom small (Nat.le_of_not_lt stop) g u pu
          ⟨(app _ (.inr (.inl rfl))).trans first,(app _ (.inr (.inr rfl))).trans second,
           (app _ (.inl (Zeros.reg _))).trans num⟩ ru
      obtain ⟨k,w,hk,hw,pw,⟨result,keep⟩,rw'⟩ :=
        ih (rem-group) (by omega) (q := q+1) (by omega) j v pv
          ⟨by rw [mv,memWrite_ne (by decide),memWrite_same],
           by rw [mv,memWrite_ne (by decide),memWrite_ne (by decide),app _ (.inr (.inr rfl)),second],
           by rw [mv,memWrite_same]⟩ rv
      have eq : rem/group = (rem-group)/group+1 := by
        have delta : rem-group+group = rem := by omega
        exact (congrArg (· / group) delta.symm).trans (Nat.add_div_right _ pos)
      refine ⟨k,w,by omega,by omega,pw,
        ⟨by rw [result,show q+1+(rem-group)/group = q+rem/group by omega],?_⟩,rw'⟩
      intro a ha
      rw [keep _ ha,mv,memWrite_ne ha.2,memWrite_ne (Zeros.scratch ha.1).1,app _ (.inl ha.1)]

end Widths

namespace Widths

private theorem init_nonempty (rom : Checked prog)
    (small : ci < Hop3ProdRam.maxCirc) (ord : len < Goldilocks.order) (nz : len ≠ 0) :
    exec prog pubIo tape 2860 2877
      (fun s => s.r0 = Goldilocks.ofNat len ∧ s.mem (t 0) = cell ci ∧
        s.mem (cm ci CmOff.LKP_GSIZE) = cell group)
      (fun s u => u.mem StdRam.S0 = cell (len-1) ∧ u.mem StdRam.S1 = cell group ∧
        MemAgreeOn protectedRam s.mem u.mem) := by
  obtain ⟨sub,c1⟩ := codeAt_split rom.init (n := 1) rfl
  obtain ⟨store,c2⟩ := codeAt_split c1 (n := 5) rfl
  obtain ⟨load,save⟩ := codeAt_split c2 (n := 6) rfl
  intro f s hp ⟨val,index,gs⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_subi 1 (codeAt_head sub) f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs (by decide) store g u pu trivial ru
  have mv : v.mem = memWrite s.mem StdRam.S0 (cell (len-1)) := by
    rw [ev,eu,val,sub_nat ord (by omega)]
  obtain ⟨k,w,hk,hw,pw,⟨mw,r0⟩,rw'⟩ :=
    Zeros.exec_read (value := Goldilocks.ofNat group) small (by decide) load j v pv
      ⟨by rw [mv,memWrite_ne (by decide),index],
       by rw [mv,memWrite_ne (Zeros.scratch (Zeros.metadata _ _)).1]; exact gs⟩ rv
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ := exec_emitStoreR0Abs (by decide) save k w pw trivial rw'
  have mz : z.mem = memWrite v.mem StdRam.S1 (cell group) := by rw [ez,mw,r0]
  refine ⟨l,z,by omega,by omega,pz,⟨by rw [mz,memWrite_ne (by decide),mv,memWrite_same],
    by rw [mz,memWrite_same],?_⟩,rz⟩
  intro a ha
  have ne : a ≠ StdRam.S1 := by
    unfold protectedRam Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP StdRam.APP_BASE at ha
    unfold StdRam.S1
    omega
  rw [mz,memWrite_ne ne,mv,memWrite_ne (Zeros.scratch ha).1]

private theorem exec_groups (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (pos : 1 ≤ group) (lim : group ≤ 8) (bounded : len ≤ Hop3ProdRam.maxLookups) :
    exec prog pubIo tape 2847 2925
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 10) = cell len ∧
        s.mem (cm ci CmOff.LKP_GSIZE) = cell group)
      (fun s u => u.mem (t 11) = cell (lookupGroups len group) ∧ MemAgreeOn divFrame s.mem u.mem) := by
  obtain ⟨set,c1⟩ := codeAt_split rom.start (n := 6) rfl
  obtain ⟨load,test⟩ := codeAt_split c1 (n := 3) rfl
  intro f s hp ⟨index,num,gs⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_set (a := t 11) (v := 1) (by decide) set f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitLoadAbs (by decide) load g u pu trivial ru
  obtain ⟨k,w,hk,hw,rw',branch⟩ := exec_emitBeqImm_split (by decide) test pv rv
  have mv : v.mem = u.mem := by rw [ev]
  have val : v.r0 = Goldilocks.ofNat len := by rw [ev,mu,memWrite_ne (by decide),num]; rfl
  have app : MemAgreeOn divFrame s.mem v.mem :=
    fun a ha => by rw [mv,mu,memWrite_ne ha.2]
  have ord := bounded.trans_lt (by decide : Hop3ProdRam.maxLookups < Goldilocks.order)
  rw [lookupGroups_eq_div_succ pos]
  rcases branch with ⟨eq,ew⟩|⟨ne,ew⟩
  · have zero := gl_ofNat_inj_of_lt ord (by decide) (val.symm.trans eq)
    have mw : w.mem = v.mem := by rw [ew]
    exact ⟨k,w,by omega,by omega,by rw [ew],
      ⟨by rw [ite_eq_left zero,mw,mv,mu,memWrite_same],by rw [mw]; exact app⟩,rw'⟩
  · have nz : len ≠ 0 := fun e => ne (by rw [val,e])
    have mw : w.mem = v.mem := by rw [ew]
    obtain ⟨l,z,hl,hz,pz,⟨rem,groupMem,keep⟩,rz⟩ :=
      init_nonempty (group := group) rom small ord nz k w (by rw [ew])
        ⟨by rw [ew]; exact val,by rw [mw,app _ ⟨Zeros.reg _,by decide⟩,index],
         by rw [mw,app _ ⟨Zeros.metadata _ _,(Zeros.apart _ _ (by decide)).symm⟩]; exact gs⟩ rw'
    obtain ⟨r,x,hr,hx,px,⟨result,kept⟩,rx⟩ :=
      exec_div (rem := len-1) (q := 1) rom pos lim
        (by unfold Hop3ProdRam.maxLookups at bounded; omega) l z pz
        ⟨rem,groupMem,by rw [keep _ (Zeros.reg _),mw,mv,mu,memWrite_same]⟩ rz
    rw [mw] at keep
    exact ⟨r,x,by omega,by omega,px,⟨by rw [result,ite_eq_right nz,Nat.add_comm 1],
      fun a ha => by rw [kept _ ha,keep _ ha.1,app _ ha]⟩,rx⟩

def frame (a : Nat) := protectedRam a ∧ a ≠ t 11 ∧ a ≠ t 12 ∧ a ≠ t 14

private theorem exec_times {q : Nat} (rom : Checked prog) (bounded : q ≤ 513) :
    exec prog pubIo tape 2925 2955 (fun s => s.mem (t 11) = cell q)
      (fun s u => q*5 ≤ Hop3ProdRam.maxWidth ∧ u.mem (t 14) = cell (q*5) ∧
        u.mem (t 12) = cell 0 ∧ MemAgreeOn frame s.mem u.mem) := by
  obtain ⟨load,c1⟩ := codeAt_split rom.times (n := 3) rfl
  obtain ⟨scale,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨store,c3⟩ := codeAt_split c2 (n := 5) rfl
  obtain ⟨test,init⟩ := codeAt_split c3 (n := 15) rfl
  intro f s hp groups run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) load f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_scaleR0 5 0 (codeAt_head scale) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitStoreR0Abs (by decide) store j v pv trivial rv
  have mw : w.mem = memWrite s.mem (t 14) (cell (q*5)) := by
    simp only [ew,ev,eu,groups,cell,GoldilocksExt5.embed,gl_mul_ofNat_eq,gl_add_ofNat_eq,
      Nat.add_zero,Nat.mul_comm 5 q]
  obtain ⟨l,z,hl,hz,pz,⟨fit,app⟩,rz⟩ :=
    exec_emitAssertLeImm rom.sub.failTrap rom.sub.assertOrd (by decide) (by decide)
      (by decide) rom.sub.cAssertU32Lt test k w pw trivial rw'
  obtain ⟨r,x,hr,hx,px,⟨mx,_⟩,rx⟩ :=
    Initialize.exec_set (a := t 12) (v := 0) (by decide) init l z pz trivial rz
  rw [mw,memWrite_same] at fit
  change (Goldilocks.ofNat (q*5)).toNat ≤ _ at fit
  rw [gl_toNat_ofNat_of_lt (by unfold Goldilocks.order; omega)] at fit
  refine ⟨r,x,by omega,by omega,px,⟨fit,
    by rw [mx,memWrite_ne (by decide),app _ (by decide),mw,memWrite_same],
    by rw [mx,memWrite_same],?_⟩,rx⟩
  intro a ha
  obtain ⟨_,a0,a1,_⟩ := Zeros.scratch ha.1
  rw [mx,memWrite_ne ha.2.2.1,app _ ⟨a0,a1⟩,mw,memWrite_ne ha.2.2.2]

private theorem compute (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (pos : 1 ≤ group) (lim : group ≤ 8) (bounded : len ≤ Hop3ProdRam.maxLookups) :
    exec prog pubIo tape 2847 2955
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 10) = cell len ∧
        s.mem (cm ci CmOff.LKP_GSIZE) = cell group)
      (fun s u => lookupGroups len group*5 ≤ Hop3ProdRam.maxWidth ∧
        u.mem (t 14) = cell (lookupGroups len group*5) ∧
        u.mem (t 12) = cell 0 ∧ MemAgreeOn frame s.mem u.mem) := by
  have groups : lookupGroups len group ≤ 513 := by
    rw [lookupGroups_eq_div_succ pos]
    have := Nat.div_le_self (len-1) group
    unfold Hop3ProdRam.maxLookups at bounded
    split <;> omega
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨val,app⟩,ru⟩ := exec_groups rom small pos lim bounded f s hp input run
  obtain ⟨j,v,hj,hv,pv,⟨fit,cell,idx,keep⟩,rv⟩ := exec_times rom groups g u pu val ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨fit,cell,idx,
    fun a ha => (keep _ ha).trans (app _ ⟨ha.1,ha.2.1⟩)⟩,rv⟩

end Widths

namespace Widths

/-- The conditional column checks performed on the actual packed node
cells. For variables in the lookup trace, the third argument is checked
against the just-computed width. -/
def CheckedColumns (m : Nat → GoldilocksExt5) (cursor count width : Nat) : Prop :=
  ∀ j < count, let v := m (Hop3ProdRam.nodeMeta+cursor+j)
    v.c0 = Goldilocks.ofNat 1 → v.c1 = Goldilocks.ofNat 2 → v.c3.toNat < width

theorem CheckedColumns.nodes_ok {m : Nat → GoldilocksExt5} {n : Nat} {xs : Array (Node Goldilocks)}
    (checks : CheckedColumns m cursor xs.size width) (lim : width ≤ Hop3ProdRam.maxWidth)
    (table : Nodes.Table m cursor n xs) (j : Nat) (hj : j < xs.size) :
    ∃ d, NodeCellOk m (m (Hop3ProdRam.nodeMeta+cursor+j)) xs[j] d := by
  obtain ⟨d,raw,_⟩ := table j hj
  exact ⟨d,Nodes.decoded_checked raw lim (checks j hj)⟩

private theorem exec_guard (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (bounded : count ≤ Hop3ProdRam.maxNodes) (index : i ≤ count) :
    exec prog pubIo tape 2955 (if i = count then 3022 else 2966)
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci CmOff.NODE_LEN) = cell count ∧
        s.mem (t 12) = cell i)
      (fun s u => u.mem = s.mem) := by
  obtain ⟨load,c1⟩ := codeAt_split rom.guardAt (n := 6) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨rd,test⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp ⟨idx,num,iter⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,got⟩,ru⟩ :=
    Zeros.exec_read (value := Goldilocks.ofNat count) small (by decide) load f s hp ⟨idx,num⟩ run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) rd j v pv trivial rv
  have same : w.mem = s.mem := by rw [ew,ev]; exact mu
  have cmp : w.r0 = w.getReg 2 ↔ i = count := by
    simp only [ew,ev,VmState.getReg,VmState.setReg,got,mu,iter,cell,GoldilocksExt5.embed]
    have ord := bounded.trans_lt (by decide : Hop3ProdRam.maxNodes < Goldilocks.order)
    exact ⟨gl_ofNat_inj_of_lt (index.trans_lt ord) ord,fun h => by rw [h]⟩
  obtain ⟨l,z,hl,hz,rz,jump⟩ :=
    exec_beq_split (rs := 2) (target := 3022) (by decide) (by decide) (codeAt_head test) pw rw'
  rcases jump with ⟨eq,ez⟩ | ⟨ne,ez⟩
  · exact ⟨l,z,by omega,by omega,by rw [ite_eq_left (cmp.mp eq),ez],by rw [ez]; exact same,rz⟩
  · exact ⟨l,z,by omega,by omega,by rw [ite_eq_right (mt cmp.mpr ne),ez],by rw [ez]; exact same,rz⟩

private theorem exec_fetch (rom : Checked prog) (span : cursor+i < Hop3ProdRam.maxNodes) :
    exec prog pubIo tape 2966 2978
      (fun s => s.mem (t 1) = cell cursor ∧ s.mem (t 12) = cell i)
      (fun s u => u.mem = s.mem ∧ u.e = s.mem (Hop3ProdRam.nodeMeta+cursor+i) ∧ u.r0 = u.e.c0) := by
  obtain ⟨base,c1⟩ := codeAt_split rom.read (n := 3) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨rd,ops⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp ⟨cur,index⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ := exec_emitLoadAbs (by decide) base f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_emitLoadAbs (by decide) rd f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_addR 2 (by decide) (codeAt_head ops) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_addi Hop3ProdRam.nodeMeta (ops 1 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_movFromR0 1 (by decide) (ops 2 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,⟨_,e7⟩,r7⟩ :=
    exec_loadMem (off := 0) (ops 3 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_ext5GetLimb 0 (by decide) (ops 4 (by decide)) f7 s7 p7 trivial r7
  have addr : (s6.r1.add (Goldilocks.ofNat 0)).toNat = Hop3ProdRam.nodeMeta+cursor+i := by
    simp only [e6,e5,e4,e3,e2,e1,VmState.setReg,VmState.getReg,cur,index,
      cell,GoldilocksExt5.embed,gl_add_ofNat_eq,Nat.add_zero]
    rw [gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxNodes at span
                                 unfold Hop3ProdRam.nodeMeta Goldilocks.order; omega)]
    omega
  rw [addr] at e7
  have m6 : s6.mem = s.mem := by rw [e6,e5,e4,e3,e2,e1]; rfl
  exact ⟨g,u,by omega,by omega,pu,by rw [eu,e7,m6]; exact ⟨rfl,rfl,rfl⟩,ru⟩


private theorem exec_compare {v : GoldilocksExt5}
    (rom : Checked prog) (bounded : width ≤ Hop3ProdRam.maxWidth) :
    exec prog pubIo tape 2989 3012
      (fun s => s.e = v ∧ s.mem (t 14) = cell width)
      (fun s u => v.c3.toNat < width ∧ MemAgreeOn protectedRam s.mem u.mem) := by
  obtain ⟨get,c1⟩ := codeAt_split rom.col (n := 1) rfl
  obtain ⟨store,test⟩ := codeAt_split c1 (n := 5) rfl
  intro f s hp ⟨limb,limit⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_ext5GetLimb 3 (by decide) (codeAt_head get) f s hp trivial run
  obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ := exec_emitStoreR0Abs (by decide) store g u pu trivial ru
  have mw : w.mem = memWrite s.mem StdRam.S0 (GoldilocksExt5.embed v.c3) := by rw [ew,eu,limb]; rfl
  obtain ⟨k,z,hk,hz,pz,⟨lt,_,app⟩,rz⟩ :=
    exec_emitAssertLtAddr rom.sub.failTrap rom.sub.assertOrd (by decide) (by decide)
      (by decide) (by decide) rom.sub.cAssertU32Lt test j w pw trivial rw'
  rw [mw,memWrite_same,memWrite_ne (by decide),limit] at lt
  change v.c3.toNat < (Goldilocks.ofNat width).toNat at lt
  rw [gl_toNat_ofNat_of_lt (bounded.trans_lt (by decide))] at lt
  refine ⟨k,z,by omega,by omega,pz,⟨lt,?_⟩,rz⟩
  intro a ha
  obtain ⟨s0,a0,a1,_⟩ := Zeros.scratch ha
  rw [app _ ⟨a0,a1⟩,mw,memWrite_ne s0]

private theorem exec_check {v : GoldilocksExt5} (rom : Checked prog)
    (bounded : width ≤ Hop3ProdRam.maxWidth) :
    exec prog pubIo tape 2978 3012
      (fun s => s.e = v ∧ s.r0 = v.c0 ∧ s.mem (t 14) = cell width)
      (fun s u => (v.c0 = Goldilocks.ofNat 1 → v.c1 = Goldilocks.ofNat 2 → v.c3.toNat < width) ∧
        MemAgreeOn protectedRam s.mem u.mem) := by
  obtain ⟨tag,c1⟩ := codeAt_split rom.varTest (n := 5) rfl
  obtain ⟨limb,source⟩ := codeAt_split c1 (n := 1) rfl
  intro f s hp ⟨node,value,limit⟩ run
  obtain ⟨g,u,hg,hu,ru,jump⟩ :=
    exec_emitBneImmSkip_split (val := 1) (target := 3012) (by decide) (by decide) tag hp run
  rcases jump with ⟨_,eu⟩|⟨ne,eu⟩
  · obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ :=
      exec_ext5GetLimb 1 (by decide) (codeAt_head limb) g u (by rw [eu]) trivial ru
    have word : w.r0 = v.c1 := by rw [ew,eu,node]; rfl
    obtain ⟨k,z,hk,hz,rz,check⟩ :=
      exec_emitBneImmSkip_split (val := 2) (target := 3012) (by decide) (by decide) source pw rw'
    rcases check with ⟨_,ez⟩|⟨ne,ez⟩
    · have mz : z.mem = s.mem := by rw [ez,ew,eu]
      obtain ⟨l,x,hl,hx,px,⟨lt,app⟩,rx⟩ := exec_compare (v := v) rom bounded k z (by rw [ez])
        ⟨by rw [ez,ew,eu]; exact node,by rw [mz,limit]⟩ rz
      rw [mz] at app
      exact ⟨l,x,by omega,by omega,px,⟨fun _ _ => lt,app⟩,rx⟩
    · exact ⟨k,z,by omega,by omega,by rw [ez],
        ⟨fun _ h => False.elim (ne (word.trans h)),fun a _ => by rw [ez,ew,eu]⟩,rz⟩
  · exact ⟨g,u,hg,hu,by rw [eu],
      ⟨fun h => False.elim (ne (value.trans h)),fun a _ => by rw [eu]⟩,ru⟩

end Widths

namespace Widths

private def scanFrame (a : Nat) : Prop := protectedRam a ∧ a ≠ t 12

private theorem scan_meta (ci off : Nat) : scanFrame (cm ci off) :=
  ⟨Zeros.metadata _ _,(Zeros.apart _ _ (by decide)).symm⟩

private theorem scan_node (cursor j : Nat) :
    scanFrame (Hop3ProdRam.nodeMeta+cursor+j) := by
  unfold scanFrame protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE Hop3ProdRam.nodeMeta
  omega

private theorem scan (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (span : cursor+count ≤ Hop3ProdRam.maxNodes) (bounded : width ≤ Hop3ProdRam.maxWidth)
    (remaining : Nat) (eq : i+remaining = count) :
    exec prog pubIo tape 2955 3022
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 1) = cell cursor ∧
        s.mem (cm ci CmOff.NODE_LEN) = cell count ∧ s.mem (t 12) = cell i ∧
        s.mem (t 14) = cell width ∧ CheckedColumns s.mem cursor i width)
      (fun s u => u.mem (t 12) = cell count ∧ u.mem (t 14) = cell width ∧
        CheckedColumns u.mem cursor count width ∧ MemAgreeOn scanFrame s.mem u.mem) := by
  induction remaining generalizing i with
  | zero =>
    intro f s hp ⟨index,_,nodes,iter,computed,done⟩ run
    have full : i = count := eq
    subst i
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_guard (count := count) (i := count) rom small
      (by omega) le_rfl f s hp ⟨index,nodes,iter⟩ run
    rw [ite_eq_left rfl] at pu
    refine ⟨g,u,hg,hu,pu,?_,ru⟩
    dsimp only
    rw [mu]
    exact ⟨iter,computed,done,memAgreeOn_refl⟩
  | succ r ih =>
    intro f s hp ⟨index,base,nodes,iter,computed,done⟩ run
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_guard (count := count) (i := i) rom small
      (by omega) (by omega) f s hp ⟨index,nodes,iter⟩ run
    rw [ite_eq_right (show i ≠ count by omega)] at pu
    obtain ⟨j,v,hj,hv,pv,⟨mv,node,val⟩,rv⟩ := exec_fetch (cursor := cursor) (i := i)
      rom (by omega) g u pu (by dsimp only; rw [mu]; exact ⟨base,iter⟩) ru
    rw [mu] at mv node
    obtain ⟨k,w,hk,hw,pw,⟨checked,app⟩,rw'⟩ :=
      exec_check (v := s.mem (Hop3ProdRam.nodeMeta+cursor+i)) rom bounded j v pv
        ⟨node,by rw [val,node],by rw [mv,computed]⟩ rv
    rw [mv] at app
    obtain ⟨l,z,hl,hz,pz,mz,rz⟩ :=
      Messages.exec_advance (i := i) (by decide) (by decide) rom.next k w pw
        ((app _ (Zeros.reg _)).trans iter) rw'
    have same : MemAgreeOn scanFrame s.mem z.mem :=
      fun a ha => by rw [mz,memWrite_ne ha.2,app _ ha.1]
    have more : CheckedColumns z.mem cursor (i+1) width := by
      intro q hq
      dsimp only
      rw [same _ (scan_node _ _)]
      by_cases eq : q = i
      · subst q; exact checked
      · exact done q (by omega)
    obtain ⟨a,y,ha,hy,py,⟨cy,wy,result,keep⟩,ry⟩ :=
      ih (i := i+1) (by omega) l z pz
        ⟨(same _ ⟨Zeros.reg _,by decide⟩).trans index,
         (same _ ⟨Zeros.reg _,by decide⟩).trans base,(same _ (scan_meta _ _)).trans nodes,
         by rw [mz,memWrite_same],(same _ ⟨Zeros.reg _,by decide⟩).trans computed,more⟩ rz
    exact ⟨a,y,by omega,by omega,py,⟨cy,wy,result,memAgreeOn_trans same keep⟩,ry⟩

end Widths

open Widths

/-- Execute the repeated-subtraction computation and the complete
stage-two scan on the same circuit. The width is capped before checking
any deferred columns. -/
theorem ProductionRom.decode_widths (ok : ProductionRom.checkWidths prog = true)
    (small : ci < Hop3ProdRam.maxCirc) (span : cursor+count ≤ Hop3ProdRam.maxNodes)
    (pos : 1 ≤ group) (lim : group ≤ 8) (bounded : len ≤ Hop3ProdRam.maxLookups) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 2847 3022
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 1) = cell cursor ∧ s.mem (t 10) = cell len ∧
        s.mem (cm ci CmOff.LKP_GSIZE) = cell group ∧ s.mem (cm ci CmOff.NODE_LEN) = cell count)
      (fun s u => lookupGroups len group*5 ≤ Hop3ProdRam.maxWidth ∧
        u.mem (t 14) = cell (lookupGroups len group*5) ∧ u.mem (t 12) = cell count ∧
        Widths.CheckedColumns u.mem cursor count (lookupGroups len group*5) ∧
        MemAgreeOn Widths.frame s.mem u.mem) := by
  have rom := Widths.checked ok
  intro f s hp ⟨index,base,length,gs,nodes⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨fit,width,iter,app⟩,ru⟩ :=
    compute rom small pos lim bounded f s hp ⟨index,length,gs⟩ run
  have metaOk : Widths.frame (cm ci CmOff.NODE_LEN) :=
    ⟨Zeros.metadata _ _,(Zeros.apart _ _ (by decide)).symm,
      (Zeros.apart _ _ (by decide)).symm,(Zeros.apart _ _ (by decide)).symm⟩
  obtain ⟨j,v,hj,hv,pv,⟨idx,val,checks,keep⟩,rv⟩ :=
    scan (i := 0) rom small span fit count (Nat.zero_add _) g u pu
      ⟨(app _ ⟨Zeros.reg _,by decide⟩).trans index,(app _ ⟨Zeros.reg _,by decide⟩).trans base,
       (app _ metaOk).trans nodes,iter,width,fun a ha => by omega⟩ ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨fit,val,idx,checks,
    fun a ha => (keep _ ⟨ha.1,ha.2.2.1⟩).trans (app _ ha)⟩,rv⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Widths.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.CheckedColumns.nodes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Widths.CheckedColumns.nodes_ok

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_widths

end Cryptix.CertiWHIR.Exec.Hop3Rom

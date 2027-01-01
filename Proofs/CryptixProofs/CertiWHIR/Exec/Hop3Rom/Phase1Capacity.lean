import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes

/-! # Derive the ordinary node count at a nonzero pool cursor

The header compares a field sum with the pool capacity. Before using that
comparison as a natural-number bound, prove that the node count fits in
RAM on every accepting execution. The successful indexed stores supply
this bound, independently of the input field representing the count.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private Nodes.exec_begin Nodes.store_packed Nodes.Checked Nodes.checked
  Nodes.keep_widths Nodes.stable_low Nodes.keep_len Nodes.stagedFrame Nodes.regular Nodes.t
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {ci nodeCur i n count start ranked : Nat} {fri : FriParams}
  {h : P1CircHeaderRes} {key claim : Digest64}

namespace Nodes

private abbrev memLimit := hop3Cdhz25ProdConfig.memSize
private abbrev stored (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)

/-- A temporary invariant for proving the bound. It needs just the
degree limb of prior nodes. It does not require a typed table before
proving the allocation fits in the designated node pool. -/
private structure Counting (m : Nat → GoldilocksExt5) (ci base i n : Nat) (h : P1CircHeaderRes) : Prop where
  widths : Widths m ci h
  cursor : m (Hop3ProdRam.t 1) = stored base
  allocated : m (Hop3ProdRam.t 2) = stored n
  index : m (Hop3ProdRam.t 12) = stored i
  size : m StdRam.S8 = GoldilocksExt5.embed h.nodeLenRaw
  degrees : Degrees m base i
  cap : n ≤ Hop3ProdRam.maxConsts
  used : base+i ≤ memLimit

private theorem counted_step (rom : Nodes.Checked prog) (more : i < h.nodeLenRaw.toNat) :
    ExecLeadsP prog pubIo memLimit tape 1791 1791
      (fun s => Counting s.mem ci nodeCur i n h)
      (fun _ u => ∃ n', Counting u.mem ci nodeCur (i+1) n' h) := by
  intro f s pc input run
  have ord : Hop3ProdRam.nodeMeta + nodeCur + i < Goldilocks.order := by
    have lim : nodeCur+i ≤ 36662 := input.used
    unfold Hop3ProdRam.nodeMeta Goldilocks.order
    omega
  obtain ⟨g,u,hg,hu,pu,⟨k,le,cap,num,⟨deg,_⟩,scalar,app⟩,ru⟩ :=
    Nodes.exec_begin (ci := ci) (h := h) rom ord input.cap more f s pc
      ⟨input.widths,input.cursor,input.allocated,input.index,input.size,input.degrees⟩ run
  have tmp (j : Nat) (small : j ≤ 12) (ne : j ≠ 2) : Nodes.stagedFrame n k (Hop3ProdRam.t j) := by
    unfold Nodes.stagedFrame frame Nodes.regular Nodes.t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool
      StdRam.APP_BASE
    omega
  obtain ⟨j,v,hj,hv,pv,⟨inside,val,next,write⟩,rv⟩ :=
    Nodes.store_packed (nodeCur := nodeCur) (i := i) rom ord g u pu
      ⟨(app _ (tmp _ (by decide) (by decide))).trans input.cursor,
       (app _ (tmp _ (by decide) (by decide))).trans input.index⟩ ru
  have same : MemAgreeOn (rangeFrame nodeCur i (i+1) n k) s.mem v.mem := by
    intro a ha
    obtain ⟨regularA,a12,a2,outNode,outConst⟩ := ha
    rw [write _ ⟨regularA,a12,by omega⟩,app _ ⟨regularA,a2,outConst⟩]
  have countV : v.mem (Hop3ProdRam.t 2) = stored k := by
    apply Eq.trans _ num
    apply write
    unfold storedFrame frame Nodes.regular Nodes.t Hop3ProdRam.t Hop3ProdRam.tBase
      Hop3ProdRam.nodeMeta StdRam.APP_BASE
    omega
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨k,Nodes.keep_widths same input.widths,(same _ (Nodes.stable_low (by decide) (by decide))).trans input.cursor,
      countV,next,(same _ Nodes.keep_len).trans input.size,?_,cap,by omega⟩,rv⟩
  intro a ha
  by_cases old : a < i
  · have valid : frame (Hop3ProdRam.nodeMeta + nodeCur + a) := by
      unfold frame Nodes.regular Hop3ProdRam.nodeMeta StdRam.APP_BASE Hop3ProdRam.tBase
      omega
    rw [write _ ⟨valid,by unfold Nodes.t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta; omega,
      by omega⟩]
    by_cases changed : Hop3ProdRam.constPool+n ≤ Hop3ProdRam.nodeMeta+nodeCur+a ∧
        Hop3ProdRam.nodeMeta+nodeCur+a < Hop3ProdRam.constPool+k
    · exact scalar _ changed.1 changed.2
    · rw [app _ ⟨valid,by unfold Nodes.t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta; omega,changed⟩]
      exact input.degrees a old
  · have eq : a = i := by omega
    rw [eq,val]
    exact deg

private theorem fits (rom : Nodes.Checked prog)
    (f : Nat) (s : VmState) (pc : s.pc = 1791)
    (current : Counting s.mem ci nodeCur i n h)
    (run : runMicroVmFuel prog pubIo memLimit tape f s = some true) :
    nodeCur + h.nodeLenRaw.toNat ≤ memLimit := by
  induction f using Nat.strongRecOn generalizing s i n with
  | ind f ih =>
    by_cases more : i < h.nodeLenRaw.toNat
    · obtain ⟨g,u,lt,_,pos,⟨k,next⟩,cont⟩ := counted_step rom more f s pc current run
      exact ih g lt u pos next cont
    · exact (Nat.add_le_add_left (Nat.le_of_not_lt more) nodeCur).trans current.used

end Nodes

/-- The pool cursor plus the decoded count fits in ordinary arithmetic.
This includes later circuits whose first node need not have index zero. -/
theorem ProductionRom.node_span {s : VmState} {fuel : Nat}
    (ok : ProductionRom.checkNodes prog = true)
    (ready : Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h)
    (base : nodeCur ≤ Hop3ProdRam.maxNodes) (cap : n ≤ Hop3ProdRam.maxConsts)
    (num : s.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat n))
    (pc : s.pc = 1791)
    (run : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    nodeCur+h.nodeLenRaw.toNat ≤ Hop3ProdRam.maxNodes := by
  have init : Nodes.Counting s.mem ci nodeCur 0 n h :=
    ⟨⟨ready.index_lt.trans_le ready.live.ncirc_le,ready.header.prep_le,
       ready.header.main_le,ready.mem_index,ready.header.prep_width,ready.header.main⟩,
     ready.mem_node,num,ready.zero,ready.node_len,fun _ bad => False.elim (Nat.not_lt_zero _ bad),
     cap,base.trans (by decide)⟩
  have bound := Nodes.fits (Nodes.checked ok) fuel s pc init run
  have ord : nodeCur+h.nodeLenRaw.toNat < Goldilocks.order := bound.trans_lt (by decide)
  have eq : (Goldilocks.ofNat nodeCur).add h.nodeLenRaw =
      Goldilocks.ofNat (nodeCur + h.nodeLenRaw.toNat) := by
    rw [← gl_add_ofNat_eq,gl_ofNat_toNat]
  have guarded := ready.header.nodes
  rw [eq,gl_toNat_ofNat_of_lt ord] at guarded
  exact guarded

/-- Execute the original typed decoder with the span obtained from
the accepting run. No bound on the untrusted count is an input. -/
theorem ProductionRom.decode_nodes_checked
    (ok : ProductionRom.checkNodes prog = true) (base : nodeCur ≤ Hop3ProdRam.maxNodes)
    (cap : n ≤ Hop3ProdRam.maxConsts) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1791 2359
      (fun s => Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h ∧
        s.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat n))
      (fun s u => ∃ n' xs, n ≤ n' ∧ Nodes.Done u.mem nodeCur n' h xs ∧
        MemAgreeOn (Nodes.rangeFrame nodeCur 0 xs.size n n') s.mem u.mem) := by
  intro f s pc input run
  have span := ProductionRom.node_span ok input.1 base cap input.2 pc run
  exact ProductionRom.decode_nodes (count := count) (romB2Start := start)
    (innerVk := key) (claimDig := claim) (fri := fri) (ci := ci) (ranked := ranked)
    (h := h) ok span cap f s pc input run

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.node_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.node_span

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_nodes_checked

end Cryptix.CertiWHIR.Exec.Hop3Rom

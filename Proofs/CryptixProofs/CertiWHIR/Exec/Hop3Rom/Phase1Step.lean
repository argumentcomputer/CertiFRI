import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Capacity
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Finish

/-! # One complete Hop 3 circuit iteration

The circuit guard, header, node loop, zero and lookup tables, width scan,
degree audit and cursor advance share a single accepting execution.
Previously allocated slices remain unchanged.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Chunks (cell cm t Mem)
open private Entry.beforeCount Entry.keep_fri Entry.keep_pow Entry.keep_digest
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry
open private Nodes.t Nodes.regular Nodes.move_cell Nodes.Table.degrees
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Zeros.t Zeros.cm Zeros.initFrame Zeros.bodyFrame Zeros.headerFrame
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Zeros
open private Lookups.t Lookups.loopFrame Lookups.ValidRow Lookups.ArgCells
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Lookups
open private Widths.t from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Widths

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {fri : FriParams} {start count n user last : Nat} {key claim : Digest64}
  {xs : Array (Node Goldilocks)} {zs : Array Nat} {ls : Array Lookup}
  {h : P1CircHeaderRes}

namespace CircuitStep

structure Pos where
  ci : Nat
  node : Nat
  consts : Nat
  zero : Nat
  lookup : Nat
  arg : Nat
  rank : Nat

def Pos.next (p : Pos) (h : P1CircHeaderRes) (xs : Array (Node Goldilocks))
    (n : Nat) (zs : Array Nat) (ls : Array Lookup) (last : Nat) : Pos :=
  ⟨p.ci+1,p.node+xs.size,n,p.zero+zs.size,p.lookup+ls.size,last,h.rankedNext⟩

structure Ready (m : Mem) (start : Nat) (key claim : Digest64) (fri : FriParams)
    (count : Nat) (p : Pos) : Prop where
  live : Entry.Live m start key claim fri count
  index : m (t 0) = cell p.ci
  node : m (t 1) = cell p.node
  consts : m (t 2) = cell p.consts
  zero : m (t 3) = cell p.zero
  lookup : m (t 4) = cell p.lookup
  arg : m (t 5) = cell p.arg
  rank : m (t 6) = cell p.rank
  ci_le : p.ci ≤ count
  node_le : p.node ≤ Hop3ProdRam.maxNodes
  const_le : p.consts ≤ Hop3ProdRam.maxConsts
  zero_le : p.zero ≤ Hop3ProdRam.maxZeros
  lookup_le : p.lookup ≤ Hop3ProdRam.maxLookups
  arg_le : p.arg ≤ Hop3ProdRam.maxLkpArgs
  rank_le : p.rank ≤ p.ci

/-- The six disjoint allocated ranges before the current iteration. -/
def prior (p : Pos) (a : Nat) : Prop :=
  (Hop3ProdRam.circMeta ≤ a ∧ a < Hop3ProdRam.circMeta+16*p.ci) ∨
  (Hop3ProdRam.nodeMeta ≤ a ∧ a < Hop3ProdRam.nodeMeta+p.node) ∨
  (Hop3ProdRam.constPool ≤ a ∧ a < Hop3ProdRam.constPool+p.consts) ∨
  (Hop3ProdRam.zeros ≤ a ∧ a < Hop3ProdRam.zeros+p.zero) ∨
  (Hop3ProdRam.lkpMeta ≤ a ∧ a < Hop3ProdRam.lkpMeta+p.lookup) ∨
  (Hop3ProdRam.lkpArgs ≤ a ∧ a < Hop3ProdRam.lkpArgs+p.arg)

structure Result (m u : Mem) (start : Nat) (key claim : Digest64) (fri : FriParams)
    (count : Nat) (p : Pos) (h : P1CircHeaderRes) (xs : Array (Node Goldilocks)) (n : Nat)
    (zs : Array Nat) (user : Nat) (ls : Array Lookup) (last : Nat) : Prop where
  ready : Ready u start key claim fri count (p.next h xs n zs ls last)
  header : ∃ a : Mem, Entry.NodeState a start key claim fri count p.ci p.node p.rank h ∧
    ∀ field, field < 16 → (field < 8 ∨ field = 12 ∨ field = 14 ∨ field = 15) →
      u (cm p.ci field) = a (cm p.ci field)
  node_len : xs.size = h.nodeLenRaw.toNat
  node_bound : p.node+xs.size ≤ Hop3ProdRam.maxNodes
  prefix_bound : h.lkpPrefRaw.toNat ≤ xs.size
  const_le : p.consts ≤ n
  arg_le : p.arg ≤ last
  nodes : Nodes.Table u p.node n xs
  zeros : Zeros.Done u p.ci p.zero xs.size user zs
  lookups : Lookups.Done u p.ci p.lookup p.arg last h.lkpPrefRaw.toNat ls
  fit : lookupGroups ls.size h.gsize*5 ≤ Hop3ProdRam.maxWidth
  checks : Widths.CheckedColumns u p.node xs.size (lookupGroups ls.size h.gsize*5)
  degree : ∃ best, 1 ≤ best ∧ best < 1024 ∧ max user best = h.maxDeg
  keep : MemAgreeOn (prior p) m u
  one : u Ram.CONST_ONE = m Ram.CONST_ONE
  inv7 : u Hop3ProdRam.constInv7 = m Hop3ProdRam.constInv7

end CircuitStep

namespace CircuitStep

variable {p : Pos} {m a b c d e u : Mem}

private theorem header_slot {i : Nat} (le : i < 6) : Entry.frame p.ci (t i) := by
  unfold Entry.frame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta StdRam.APP_BASE
  omega

private theorem node_low {q : Nat} (prot : Zeros.protectedRam q) (hi : q < Hop3ProdRam.nodeMeta)
    (safe : ¬ (t 12 ≤ q ∧ q ≤ t 19)) (ne : q ≠ t 2) :
    Nodes.rangeFrame p.node 0 xs.size p.consts n q := by
  unfold Nodes.rangeFrame Nodes.frame Nodes.regular Nodes.t Hop3ProdRam.t
  unfold Zeros.protectedRam at prot
  unfold t Hop3ProdRam.t at safe ne
  unfold Hop3ProdRam.nodeMeta at hi
  unfold Hop3ProdRam.nodeMeta Hop3ProdRam.constPool
  omega

private theorem zero_low {q : Nat} (prot : Zeros.protectedRam q) (hi : q < Hop3ProdRam.zeros)
    (safe : ¬ (t 10 ≤ q ∧ q ≤ t 15)) (ne : q ≠ t 3)
    (off : q ≠ cm p.ci CmOff.ZERO_OFF) (len : q ≠ cm p.ci CmOff.ZERO_LEN)
    (deg : q ≠ cm p.ci CmOff.USER_MAX) :
    Zeros.frame p.ci p.zero (p.zero+zs.size) q := by
  refine ⟨⟨⟨prot,off,len,?_,?_⟩,?_⟩,⟨prot,ne,?_,?_⟩,deg⟩
  all_goals
    unfold t Hop3ProdRam.t at safe
    unfold Hop3ProdRam.zeros at hi
    dsimp only [Zeros.t,Hop3ProdRam.t,Hop3ProdRam.zeros]
    omega

private theorem lookup_low {q : Nat} (prot : Zeros.protectedRam q) (hi : q < Hop3ProdRam.lkpMeta)
    (safe : ¬ (t 10 ≤ q ∧ q ≤ t 18)) (nr : q ≠ t 4) (na : q ≠ t 5)
    (off : q ≠ cm p.ci CmOff.LKP_OFF) (len : q ≠ cm p.ci CmOff.LKP_LEN) :
    Lookups.frame p.ci p.lookup (p.lookup+ls.size) p.arg last q := by
  refine ⟨⟨prot,off,len,?_,?_⟩,⟨prot,nr,na,?_,?_,?_,?_⟩⟩
  all_goals
    unfold t Hop3ProdRam.t at safe
    unfold Hop3ProdRam.lkpMeta at hi
    dsimp only [Zeros.t,Lookups.t,Hop3ProdRam.t,Hop3ProdRam.lkpMeta,Hop3ProdRam.lkpArgs]
    omega

private theorem no_meta {i : Nat} (le : i < 20) (ci field : Nat) : t i ≠ cm ci field := by
  unfold t Hop3ProdRam.t Hop3ProdRam.tBase cm Hop3ProdRam.circMeta
  omega

private theorem zero_tmp {k : Nat} (lo : k < 10) (ne : k ≠ 3) :
    Zeros.frame p.ci p.zero (p.zero+zs.size) (t k) := by
  apply zero_low _ _ _ (by unfold t Hop3ProdRam.t; omega) (no_meta (by omega) _ _)
    (no_meta (by omega) _ _) (no_meta (by omega) _ _)
  · unfold Zeros.protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
    omega
  · unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.zeros
    omega
  · unfold t Hop3ProdRam.t
    omega

private theorem lookup_tmp {k : Nat} (lo : k < 10) (nr : k ≠ 4) (na : k ≠ 5) :
    Lookups.frame p.ci p.lookup (p.lookup+ls.size) p.arg last (t k) := by
  apply lookup_low _ _ _ (by unfold t Hop3ProdRam.t; omega) (by unfold t Hop3ProdRam.t; omega)
    (no_meta (by omega) _ _) (no_meta (by omega) _ _)
  · unfold Zeros.protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
    omega
  · unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.lkpMeta
    omega
  · unfold t Hop3ProdRam.t
    omega

private theorem tmp_node {k : Nat} (lo : k < 12) (ne : k ≠ 2) :
    Nodes.rangeFrame p.node 0 xs.size p.consts n (t k) := by
  apply node_low _ _ _ (by unfold t Hop3ProdRam.t; omega)
  · unfold Zeros.protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
    omega
  · unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
    omega
  · unfold t Hop3ProdRam.t
    omega

private theorem current {field : Nat} (small : p.ci < Hop3ProdRam.maxCirc) (lim : field < 16) :
    Zeros.protectedRam (cm p.ci field) ∧ cm p.ci field < Hop3ProdRam.nodeMeta ∧
    t 19 < cm p.ci field := by
  unfold Hop3ProdRam.maxCirc at small
  unfold Zeros.protectedRam StdRam.APP_BASE cm Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta
    t Hop3ProdRam.t Hop3ProdRam.tBase
  omega

private theorem node_meta {field : Nat} (small : p.ci < Hop3ProdRam.maxCirc) (lim : field < 16) :
    Nodes.rangeFrame p.node 0 xs.size p.consts n (cm p.ci field) := by
  obtain ⟨prot,hi,lo⟩ := current small lim
  exact node_low prot hi (by omega) (no_meta (by decide) _ _).symm

private theorem zero_meta {field : Nat} (small : p.ci < Hop3ProdRam.maxCirc) (lim : field < 16)
    (ok : field < 8 ∨ field = 12 ∨ field = 14 ∨ field = 15) :
    Zeros.frame p.ci p.zero (p.zero+zs.size) (cm p.ci field) := by
  obtain ⟨prot,hi,lo⟩ := current small lim
  refine zero_low prot (hi.trans (by decide))
    (by unfold t Hop3ProdRam.t at lo ⊢; omega) (no_meta (by decide) _ _).symm ?_ ?_ ?_
  all_goals dsimp only [cm,CmOff.ZERO_OFF,CmOff.ZERO_LEN,CmOff.USER_MAX]; omega

private theorem lookup_meta {field : Nat} (small : p.ci < Hop3ProdRam.maxCirc)
    (lim : field < 16) (ok : field ≠ 10 ∧ field ≠ 11) :
    Lookups.frame p.ci p.lookup (p.lookup+ls.size) p.arg last (cm p.ci field) := by
  obtain ⟨prot,hi,lo⟩ := current small lim
  refine lookup_low prot (hi.trans (by decide))
    (by unfold t Hop3ProdRam.t at lo ⊢; omega) (no_meta (by decide) _ _).symm
    (no_meta (by decide) _ _).symm ?_ ?_
  all_goals dsimp only [cm,CmOff.LKP_OFF,CmOff.LKP_LEN]; omega

end CircuitStep

namespace CircuitStep

variable {p : Pos} {m a b c d e u : Mem}

private structure Trail (m a b c d : Mem) (start : Nat) (key claim : Digest64) (fri : FriParams)
    (count : Nat) (p : Pos) (h : P1CircHeaderRes) (xs : Array (Node Goldilocks)) (n : Nat)
    (zs : Array Nat) (user : Nat) (ls : Array Lookup) (last : Nat) : Prop where
  input : Ready m start key claim fri count p
  header : Entry.NodeState a start key claim fri count p.ci p.node p.rank h
  hf : MemAgreeOn (Entry.frame p.ci) m a
  nodes : Nodes.Done b p.node n h xs
  const_le : p.consts ≤ n
  nf : MemAgreeOn (Nodes.rangeFrame p.node 0 xs.size p.consts n) a b
  zeros : Zeros.Done c p.ci p.zero xs.size user zs
  user_tmp : c (t 13) = cell user
  zf : MemAgreeOn (Zeros.frame p.ci p.zero (p.zero+zs.size)) b c
  lookups : Lookups.Done d p.ci p.lookup p.arg last h.lkpPrefRaw.toNat ls
  arg_le : p.arg ≤ last
  lf : MemAgreeOn (Lookups.frame p.ci p.lookup (p.lookup+ls.size) p.arg last) c d

private theorem prefix_bound (header : Entry.NodeState a start key claim fri count p.ci p.node p.rank h)
    (nodes : Nodes.Done b p.node n h xs) : h.lkpPrefRaw.toNat ≤ xs.size := by
  have length := nodes.length
  have span := nodes.span
  have pref := header.header.prefix_lt
  have small : h.nodeLenRaw.toNat + (Goldilocks.ofNat 1).toNat < Goldilocks.order := by
    rw [gl_ofNat_one,gl_toNat_one]
    unfold Hop3ProdRam.maxNodes at span
    unfold Goldilocks.order
    omega
  rw [gl_add_toNat_of_lt small,gl_ofNat_one,gl_toNat_one] at pref
  omega

private theorem exec_tables (ok : ProductionRom.checkLookups prog = true) (index : p.ci < count) :
    Chunks.exec prog pubIo tape 1227 2847
      (fun s => Ready s.mem start key claim fri count p)
      (fun s u => ∃ h xs n zs user ls last a b c,
        Trail s.mem a b c u.mem start key claim fri count p h xs n zs user ls last) := by
  have zeroOk := (Bool.and_eq_true_iff.mp ok).1
  have nodeOk := (Bool.and_eq_true_iff.mp zeroOk).1
  have entryOk := (Bool.and_eq_true_iff.mp nodeOk).1
  intro f s hp input run
  have small := index.trans_le input.live.ncirc_le
  obtain ⟨g,v,hg,hv,pv,⟨h,header,hf⟩,rv⟩ :=
    ProductionRom.circuit_header (romB2Start := start) (innerVk := key) (claimDig := claim)
      (fri := fri) entryOk index input.node_le input.rank_le f s hp
      ⟨input.live,input.index,input.node,input.rank⟩ run
  obtain ⟨j,w,hj,hw,pw,⟨n,xs,le,nodes,nf⟩,rw'⟩ :=
    ProductionRom.decode_nodes_checked (start := start) (key := key) (claim := claim)
      (fri := fri) (count := count) (ci := p.ci) (ranked := p.rank) (h := h)
      nodeOk input.node_le input.const_le g v pv
      ⟨header,(hf _ (header_slot (by decide))).trans input.consts⟩ rv
  have length : w.mem (cm p.ci CmOff.NODE_LEN) = cell xs.size := by
    rw [nf _ (node_meta small (by decide)),nodes.length,cell,gl_ofNat_toNat]
    exact header.header.node_len
  have idW := (nf _ (tmp_node (by decide) (by decide))).trans header.mem_index
  obtain ⟨k,z,hk,hz,pz,⟨zs,user,zeros,tmp,zf⟩,rz⟩ :=
    ProductionRom.decode_zeros_with_user zeroOk small nodes.span input.zero_le j w pw
      ⟨idW,(nf _ (tmp_node (by decide) (by decide))).trans header.mem_node,
       by rw [nf _ (tmp_node (by decide) (by decide)),hf _ (header_slot (by decide)),input.zero],
       length,Nodes.Table.degrees nodes.cells⟩ rw'
  have prefBound := prefix_bound (p := p) header nodes
  have pref : z.mem (cm p.ci CmOff.LKP_PREF) = cell h.lkpPrefRaw.toNat := by
    rw [zf _ (zero_meta small (by decide) (by decide)),nf _ (node_meta small (by decide)),cell,
      gl_ofNat_toNat]
    exact header.header.lookup_pref
  obtain ⟨l,x,hl,hx,px,⟨ls,last,argLe,look,lf⟩,rx⟩ :=
    ProductionRom.decode_lookups ok small (prefBound.trans (by have := nodes.span; omega))
      input.lookup_le input.arg_le k z pz
      ⟨(zf _ (zero_tmp (by decide) (by decide))).trans idW,pref,
       by rw [zf _ (zero_tmp (by decide) (by decide)),nf _ (tmp_node (by decide) (by decide)),
         hf _ (header_slot (by decide)),input.lookup],
       by rw [zf _ (zero_tmp (by decide) (by decide)),nf _ (tmp_node (by decide) (by decide)),
         hf _ (header_slot (by decide)),input.arg]⟩ rz
  exact ⟨l,x,by omega,by omega,px,⟨h,xs,n,zs,user,ls,last,v.mem,w.mem,z.mem,
    ⟨input,header,hf,nodes,le,nf,zeros,tmp,zf,look,argLe,lf⟩⟩,rx⟩

private theorem Trail.small (path : Trail m a b c d start key claim fri count p h xs n zs user ls last) :
    p.ci < Hop3ProdRam.maxCirc := path.header.index_lt.trans_le path.input.live.ncirc_le

private theorem Trail.metadata (path : Trail m a b c d start key claim fri count p h xs n zs user ls last)
    {field : Nat} (lim : field < 16) (ok : field < 8 ∨ field = 12 ∨ field = 14 ∨ field = 15) :
    d (cm p.ci field) = a (cm p.ci field) := by
  rw [path.lf _ (lookup_meta path.small lim (by omega)),path.zf _ (zero_meta path.small lim ok),
    path.nf _ (node_meta path.small lim)]

private theorem Trail.carry (path : Trail m a b c d start key claim fri count p h xs n zs user ls last)
    {k : Nat} (lim : k < 2 ∨ k = 6) : d (t k) = a (t k) := by
  rw [path.lf _ (lookup_tmp (by omega) (by omega) (by omega)),
    path.zf _ (zero_tmp (by omega) (by omega)),path.nf _ (tmp_node (by omega) (by omega))]

private theorem Trail.node_cells (path : Trail m a b c d start key claim fri count p h xs n zs user ls last) :
    Nodes.Table d p.node n xs := by
  have same (q : Nat) (low : Hop3ProdRam.nodeMeta ≤ q) (hi : q < Hop3ProdRam.zeros) :
      d q = b q := by
    have endMeta : cm p.ci 15 < Hop3ProdRam.nodeMeta := (current path.small (by decide)).2.1
    have prot : Zeros.protectedRam q := .inr (.inr (le_trans (by decide) low))
    have lim := hi.trans (by decide : Hop3ProdRam.zeros < Hop3ProdRam.lkpMeta)
    unfold cm Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta at endMeta
    unfold Hop3ProdRam.nodeMeta at low
    refine (path.lf _ ?_).trans (path.zf _ ?_)
    · apply lookup_low prot lim
      all_goals dsimp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta,
        CmOff.LKP_OFF,CmOff.LKP_LEN]; omega
    · apply zero_low prot hi
      all_goals dsimp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta,
        CmOff.ZERO_OFF,CmOff.ZERO_LEN,CmOff.USER_MAX]; omega
  intro j hj
  obtain ⟨deg,raw,lit⟩ := path.nodes.cells j hj
  have bound := path.nodes.span
  unfold Hop3ProdRam.maxNodes at bound
  dsimp only
  rw [same _ (by omega) (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.zeros; omega)]
  refine ⟨deg,Nodes.move_cell raw lit le_rfl ?_⟩
  intro k hk
  have cap := path.nodes.constants
  unfold Hop3ProdRam.maxConsts at cap
  exact same _ (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.constPool; omega)
    (by unfold Hop3ProdRam.constPool Hop3ProdRam.zeros; omega)

end CircuitStep

namespace CircuitStep

variable {p : Pos} {m a b c d e u : Mem}

private theorem Trail.zero_cells (path : Trail m a b c d start key claim fri count p h xs n zs user ls last) :
    Zeros.Done d p.ci p.zero xs.size user zs := by
  have z := path.zeros
  refine ⟨z.span,z.max_lt,(path.lf _ (lookup_meta path.small (by decide) (by decide))).trans z.zero_off,
    (path.lf _ (lookup_meta path.small (by decide) (by decide))).trans z.zero_len,
    (path.lf _ (lookup_meta path.small (by decide) (by decide))).trans z.max_cell,
    (path.lf _ (lookup_tmp (by decide) (by decide) (by decide))).trans z.cursor,?_⟩
  intro j hj
  obtain ⟨le,val⟩ := z.cells j hj
  have lim := z.span
  have ci := path.small
  unfold Hop3ProdRam.maxCirc at ci
  unfold Hop3ProdRam.maxZeros at lim
  refine ⟨le,(path.lf _ ?_).trans val⟩
  apply lookup_low
  all_goals dsimp only [Zeros.protectedRam,StdRam.APP_BASE,t,Hop3ProdRam.t,Hop3ProdRam.tBase,
    cm,Hop3ProdRam.circMeta,CmOff.LKP_OFF,CmOff.LKP_LEN,Hop3ProdRam.zeros,Hop3ProdRam.lkpMeta]; omega

private theorem Trail.user_cell (path : Trail m a b c d start key claim fri count p h xs n zs user ls last) :
    d (t 13) = cell user := by
  refine (path.lf _ ?_).trans path.user_tmp
  unfold Lookups.frame Zeros.headerFrame Lookups.loopFrame Zeros.protectedRam Zeros.cm Zeros.t
    Lookups.t t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta Hop3ProdRam.lkpMeta
    Hop3ProdRam.lkpArgs StdRam.APP_BASE CmOff.LKP_OFF CmOff.LKP_LEN
  omega

private theorem Trail.view (path : Trail m a b c d start key claim fri count p h xs n zs user ls last) :
    Chunks.View d p.ci p.node xs.size p.lookup ls.size h.gsize :=
  Chunks.view_of_tables path.small path.nodes.span (prefix_bound (p := p) path.header path.nodes)
    path.header.header.group_pos path.header.header.group_le
    ((path.carry (by decide)).trans path.header.mem_index)
    ((path.carry (by decide)).trans path.header.mem_node)
    ((path.metadata (by decide) (by decide)).trans path.header.header.group)
    path.node_cells path.lookups

private def later (a : Nat) :=
  (Zeros.protectedRam a ∧ a < Hop3ProdRam.nCirc+1) ∨
  (t 2 ≤ a ∧ a ≤ t 10) ∨ Hop3ProdRam.circMeta ≤ a

private theorem survives {q : Nat} (hq : later q) : Widths.frame q ∧ Chunks.finishedFrame q := by
  unfold later Zeros.protectedRam StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase
    Hop3ProdRam.circMeta Hop3ProdRam.nCirc at hq
  unfold Widths.frame Widths.t Chunks.finishedFrame Chunks.frame Zeros.protectedRam
    StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friRow
  omega

private theorem late_slot {i : Nat} (lo : 2 ≤ i) (hi : i ≤ 10) : later (t i) :=
  .inr (.inl (by unfold t Hop3ProdRam.t; omega))

private theorem late_cm (ci k : Nat) : later (cm ci k) :=
  .inr (.inr (by unfold cm; omega))

private theorem width_view {q : Nat} (h : Chunks.viewFrame q) : Widths.frame q := by
  unfold Chunks.viewFrame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta at h
  unfold Widths.frame Widths.t Zeros.protectedRam StdRam.APP_BASE Hop3ProdRam.t Hop3ProdRam.tBase
  omega

private structure Final (d u : Mem) (p : Pos) (h : P1CircHeaderRes)
    (xs : Array (Node Goldilocks)) (user : Nat) (ls : Array Lookup) : Prop where
  index : u (t 0) = cell (p.ci+1)
  node : u (t 1) = cell (p.node+xs.size)
  degree : ∃ best, 1 ≤ best ∧ best < 1024 ∧ max user best = h.maxDeg
  fit : lookupGroups ls.size h.gsize*5 ≤ Hop3ProdRam.maxWidth
  checks : Widths.CheckedColumns u p.node xs.size (lookupGroups ls.size h.gsize*5)
  keep : MemAgreeOn later d u

private theorem finish (ok : ProductionRom.checkChunks prog = true)
    (path : Trail m a b c d start key claim fri count p h xs n zs user ls last) :
    Chunks.exec prog pubIo tape 2847 1227 (fun s => s.mem = d)
      (fun _ u => Final d u.mem p h xs user ls) := by
  intro f s hp initial run
  have view := path.view
  have len : d (cm p.ci CmOff.NODE_LEN) = cell xs.size := by
    rw [path.metadata (by decide) (by decide),path.nodes.length,cell,gl_ofNat_toNat]
    exact path.header.header.node_len
  have span := path.lookups.span
  obtain ⟨g,v,hg,hv,pv,⟨fit,_,_,checks,app⟩,rv⟩ :=
    ProductionRom.decode_widths (cursor := p.node) (len := ls.size)
      (Bool.and_eq_true_iff.mp ok).1 path.small path.nodes.span view.pos view.limit
      (by omega) f s hp
      (by dsimp only; rw [initial]; exact ⟨view.index,view.node,path.lookups.len_tmp,view.groups,len⟩) run
  rw [initial] at app
  have live := Chunks.view_keep view (m' := v.mem) (fun _ h => app _ (width_view h))
  have temp : v.mem (t 13) = cell user :=
    (app _ (by unfold Widths.frame Zeros.protectedRam; decide)).trans path.user_cell
  have maxDeg : v.mem (cm p.ci CmOff.MAX_DEG) = cell h.maxDeg :=
    ((app _ (survives (late_cm _ _)).1).trans
      (path.metadata (by decide) (by decide))).trans path.header.header.degree
  obtain ⟨k,w,hk,hw,pw,⟨idx,cur,⟨best,pos,lim,expected,_⟩,kept⟩,rw'⟩ :=
    ProductionRom.finish_circuit (ci := p.ci) (nodeCur := p.node) (count := xs.size) (off := p.lookup)
      (len := ls.size) (group := h.gsize) ok path.zeros.max_lt path.header.header.degree_lt
      g v pv ⟨live,temp,maxDeg,(app _ (survives (late_cm _ _)).1).trans len⟩ rv
  refine ⟨k,w,hk.trans hg,hv.trans hw,pw,⟨idx,cur,⟨best,pos,lim,expected⟩,fit,?_,?_⟩,rw'⟩
  · intro j hj
    dsimp only
    rw [kept _ (survives (.inr (.inr (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta; omega)))).2]
    exact checks _ hj
  · intro q hq
    exact (kept _ (survives hq).2).trans (app _ (survives hq).1)

end CircuitStep

namespace CircuitStep

variable {p : Pos} {m a b c d u : Mem}

private theorem late_node {q : Nat} (lo : Hop3ProdRam.nodeMeta ≤ q) : later q :=
  .inr (.inr ((by decide : Hop3ProdRam.circMeta ≤ Hop3ProdRam.nodeMeta).trans lo))

private theorem keep_nodes (app : MemAgreeOn later d u) (table : Nodes.Table d p.node n xs) :
    Nodes.Table u p.node n xs := by
  intro i hi
  obtain ⟨deg,raw,lit⟩ := table i hi
  dsimp only
  rw [app _ (late_node (by omega))]
  exact ⟨deg,Nodes.move_cell raw lit le_rfl
    (fun _ _ => app _ (late_node (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.constPool; omega)))⟩

private theorem keep_zeros (app : MemAgreeOn later d u)
    (table : Zeros.Done d p.ci p.zero xs.size user zs) :
    Zeros.Done u p.ci p.zero xs.size user zs := by
  refine ⟨table.span,table.max_lt,(app _ (late_cm _ _)).trans table.zero_off,
    (app _ (late_cm _ _)).trans table.zero_len,(app _ (late_cm _ _)).trans table.max_cell,
    (app _ (late_slot (by decide) (by decide))).trans table.cursor,?_⟩
  intro j hj
  obtain ⟨lim,val⟩ := table.cells j hj
  exact ⟨lim,(app _ (late_node (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.zeros; omega))).trans val⟩

private theorem keep_lookups {pref : Nat} (app : MemAgreeOn later d u)
    (table : Lookups.Done d p.ci p.lookup p.arg last pref ls) :
    Lookups.Done u p.ci p.lookup p.arg last pref ls := by
  refine ⟨table.span,table.args_le,(app _ (late_cm _ _)).trans table.offset,
    (app _ (late_cm _ _)).trans table.length,(app _ (late_slot (by decide) (by decide))).trans table.len_tmp,
    (app _ (late_slot (by decide) (by decide))).trans table.cursor,
    (app _ (late_slot (by decide) (by decide))).trans table.arguments,?_⟩
  intro j hj
  obtain ⟨k,lo,hi,lim,row,values⟩ := table.cells j hj
  refine ⟨k,lo,hi,lim,?_,?_⟩
  · exact (app _ (late_node (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.lkpMeta; omega))).trans row
  · intro i hi
    obtain ⟨bound,val⟩ := values i hi
    exact ⟨bound,(app _ (late_node (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.lkpArgs; omega))).trans val⟩

private theorem low_after (path : Trail m a b c d start key claim fri count p h xs n zs user ls last)
    (app : MemAgreeOn later d u)
    (q : Nat) (prot : Zeros.protectedRam q) (hi : q < Hop3ProdRam.nCirc+1) : u q = a q := by
  refine (app _ (.inl ⟨prot,hi⟩)).trans
    ((path.lf _ ?_).trans ((path.zf _ ?_).trans (path.nf _ ?_)))
  · apply lookup_low prot
    all_goals
      unfold Hop3ProdRam.nCirc at hi
      dsimp only [Hop3ProdRam.lkpMeta,t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta]
      omega
  · apply zero_low prot
    all_goals
      unfold Hop3ProdRam.nCirc at hi
      dsimp only [Hop3ProdRam.zeros,t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta]
      omega
  · apply node_low prot
    all_goals
      unfold Hop3ProdRam.nCirc at hi
      dsimp only [Hop3ProdRam.nodeMeta,t,Hop3ProdRam.t,Hop3ProdRam.tBase]
      omega

private theorem live_after (path : Trail m a b c d start key claim fri count p h xs n zs user ls last)
    (app : MemAgreeOn later d u) : Entry.Live u start key claim fri count := by
  have same := low_after path app
  have kept : MemAgreeOn Entry.beforeCount a u := by
    intro q hq
    exact same q (.inr (.inr hq.1)) (Nat.lt_succ_of_lt hq.2)
  have live := path.header.live
  exact ⟨(same _ (.inr (.inl rfl)) (by decide)).trans live.mem_sp,
    (same _ (.inl (.inl rfl)) (by decide)).trans live.mem_b2Next,
    Entry.keep_digest kept (by decide) (by decide) live.pubInnerVk_ok,
    Entry.keep_digest kept (by decide) (by decide) live.pubClaimDig_ok,
    Entry.keep_fri kept live.fri_ok,Entry.keep_pow kept live.pow2_ok,live.ncirc_pos,live.ncirc_le,
    (same _ (by unfold Zeros.protectedRam; decide) (by decide)).trans live.mem_nCirc⟩

private theorem after_step (path : Trail m a b c d start key claim fri count p h xs n zs user ls last)
    (done : Final d u p h xs user ls) :
    Ready u start key claim fri count (p.next h xs n zs ls last) := by
  have endCell (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 6) := done.keep _ (late_slot lo (i := k) (by omega))
  refine ⟨live_after path done.keep,done.index,done.node,?_,
    (endCell 3 (by decide) (by decide)).trans path.zero_cells.cursor,
    (endCell 4 (by decide) (by decide)).trans path.lookups.cursor,
    (endCell 5 (by decide) (by decide)).trans path.lookups.arguments,?_,
    path.header.index_lt,path.nodes.span,path.nodes.constants,path.zeros.span,path.lookups.span,
    path.lookups.args_le,?_⟩
  · exact (endCell 2 (by decide) (by decide)).trans
      ((path.lf _ (lookup_tmp (by decide) (by decide) (by decide))).trans
        ((path.zf _ (zero_tmp (by decide) (by decide))).trans path.nodes.counter))
  · exact (endCell 6 (by decide) (by decide)).trans
      ((path.carry (by decide)).trans path.header.header.rank)
  · change h.rankedNext ≤ p.ci+1
    have bound := path.input.rank_le
    rcases path.header.header.prep with ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,_,eq,_⟩ <;> omega

end CircuitStep

namespace CircuitStep

variable {p : Pos} {m a b c d u : Mem}

private theorem prior_frames (path : Trail m a b c d start key claim fri count p h xs n zs user ls last)
    {q : Nat} (old : prior p q) :
    Entry.frame p.ci q ∧ Nodes.rangeFrame p.node 0 xs.size p.consts n q ∧
    Zeros.frame p.ci p.zero (p.zero+zs.size) q ∧
    Lookups.frame p.ci p.lookup (p.lookup+ls.size) p.arg last q ∧ later q := by
  have nc := path.small
  have nb := path.nodes.span
  have firstConst := path.const_le
  have firstArg := path.arg_le
  have cc := path.nodes.constants
  have zb := path.zeros.span
  have lb := path.lookups.span
  have ac := path.lookups.args_le
  unfold prior Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta Hop3ProdRam.constPool Hop3ProdRam.zeros
    Hop3ProdRam.lkpMeta Hop3ProdRam.lkpArgs at old
  unfold Hop3ProdRam.maxCirc at nc
  unfold Hop3ProdRam.maxNodes at nb
  unfold Hop3ProdRam.maxConsts at cc
  unfold Hop3ProdRam.maxZeros at zb
  unfold Hop3ProdRam.maxLookups at lb
  unfold Hop3ProdRam.maxLkpArgs at ac
  have high : 3024 ≤ q := by omega
  have untouched : ¬ (3024+16*p.ci ≤ q ∧ q < 3024+16*p.ci+16) := by omega
  have noNode : ¬ (3536+p.node ≤ q ∧ q < 3536+p.node+xs.size) := by omega
  have noConst : ¬ (7632+p.consts ≤ q ∧ q < 7632+n) := by omega
  have noZero : ¬ (8144+p.zero ≤ q ∧ q < 8144+(p.zero+zs.size)) := by omega
  have noLookup : ¬ (9168+p.lookup ≤ q ∧ q < 9168+(p.lookup+ls.size)) := by omega
  have noArg : ¬ (9680+p.arg ≤ q ∧ q < 9680+last) := by omega
  have app : StdRam.APP_BASE ≤ q := (by decide : StdRam.APP_BASE ≤ 3024).trans high
  have cmNe (field : Nat) (hi : field < 16) : q ≠ cm p.ci field := by
    unfold cm Hop3ProdRam.circMeta
    omega
  have ne (k : Nat) (lo : k < 20) : q ≠ t k := by
    unfold t Hop3ProdRam.t Hop3ProdRam.tBase
    omega
  have reg : Zeros.protectedRam q := .inr (.inr app)
  refine ⟨⟨.inl app,?_,untouched⟩,
    ⟨⟨.inr (.inr (.inr (.inr app))),?_⟩,ne _ (by decide),ne _ (by decide),noNode,noConst⟩,
    ⟨⟨⟨reg,cmNe _ (by decide),cmNe _ (by decide),ne _ (by decide),ne _ (by decide)⟩,ne _ (by decide)⟩,
      ⟨reg,ne _ (by decide),?_,noZero⟩,cmNe _ (by decide)⟩,
    ⟨⟨reg,cmNe _ (by decide),cmNe _ (by decide),ne _ (by decide),ne _ (by decide)⟩,
      ⟨reg,ne _ (by decide),ne _ (by decide),ne _ (by decide),?_,noLookup,noArg⟩⟩,
    .inr (.inr high)⟩
  · unfold Hop3ProdRam.tBase; omega
  · unfold Hop3ProdRam.tBase; omega
  · unfold Zeros.t Hop3ProdRam.t Hop3ProdRam.tBase; omega
  · unfold Lookups.t Hop3ProdRam.t Hop3ProdRam.tBase; omega

private theorem assemble (path : Trail m a b c d start key claim fri count p h xs n zs user ls last)
    (done : Final d u p h xs user ls) :
    Result m u start key claim fri count p h xs n zs user ls last := by
  refine ⟨after_step path done,⟨a,path.header,?_⟩,
    path.nodes.length,path.nodes.span,prefix_bound (p := p) path.header path.nodes,
    path.const_le,path.arg_le,keep_nodes (p := p) done.keep path.node_cells,
    keep_zeros (p := p) (xs := xs) done.keep path.zero_cells,
    keep_lookups (p := p) done.keep path.lookups,done.fit,done.checks,done.degree,?_,?_,?_⟩
  · intro field lim ok
    exact (done.keep _ (late_cm _ _)).trans (path.metadata lim ok)
  · intro q old
    obtain ⟨hf,nf,zf,lf,after⟩ := prior_frames path old
    rw [done.keep _ after,path.lf _ lf,path.zf _ zf,path.nf _ nf,path.hf _ hf]
  · refine (low_after path done.keep Ram.CONST_ONE (by unfold Zeros.protectedRam; decide)
      (by decide)).trans (path.hf _ ?_)
    exact ⟨.inr rfl,by decide,by unfold Hop3ProdRam.circMeta Ram.CONST_ONE; omega⟩
  · refine (low_after path done.keep Hop3ProdRam.constInv7
      (by unfold Zeros.protectedRam; decide) (by decide)).trans (path.hf _ ?_)
    exact ⟨.inl (by decide),by decide,by unfold Hop3ProdRam.circMeta Hop3ProdRam.constInv7; omega⟩

end CircuitStep

open CircuitStep

/-- A checked nonterminal iteration of the production circuit loop. All
six earlier table slices are preserved. Every bound in the returned
state comes from the parser, the executed control flow or the previous
cursor invariant. -/
theorem ProductionRom.circuit_step {p : Pos} (ok : ProductionRom.checkChunks prog = true)
    (index : p.ci < count) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1227 1227
      (fun s => Ready s.mem start key claim fri count p)
      (fun s u => ∃ h xs n zs user ls last, Result s.mem u.mem start key claim fri count p h xs n zs user ls last) := by
  intro f s hp input run
  have widthOk := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨g,v,hg,hv,pv,⟨h,xs,n,zs,user,ls,last,a,b,c,path⟩,rv⟩ :=
    exec_tables (start := start) (key := key) (claim := claim) (fri := fri)
      (Bool.and_eq_true_iff.mp widthOk).1 index f s hp input run
  obtain ⟨k,w,hk,hw,pw,done,rw'⟩ := finish ok path g v pv rfl rv
  exact ⟨k,w,hk.trans hg,hv.trans hw,pw,⟨h,xs,n,zs,user,ls,last,assemble path done⟩,rw'⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.circuit_step

end Cryptix.CertiWHIR.Exec.Hop3Rom

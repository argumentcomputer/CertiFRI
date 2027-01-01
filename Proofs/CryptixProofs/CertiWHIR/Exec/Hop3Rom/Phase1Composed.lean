import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Tables
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Widths

/-! # Reconstruct the first circuit of the production system

The header, node and lookup tables and zero constraints come from the
same accepting run. Use the executed width computation and column scan
to discharge the remaining node obligations. The result is the circuit
memory invariant consumed by key hashing. The subsequent degree audit
and the remaining circuits are separate steps.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private Widths.t from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Widths
open private Nodes.move_cell from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Tables.preserve_live from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Tables

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {fri : FriParams} {start count n user last : Nat} {key claim : Digest64}
  {xs : Array (Node Goldilocks)} {zs : Array Nat} {ls : Array Lookup}
  {h : P1CircHeaderRes}

namespace Tables

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (i : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat i)

/-- Build the logical circuit without supplying any additional metadata. -/
def circuit (h : P1CircHeaderRes) (xs : Array (Node Goldilocks)) (zs : Array Nat)
    (ls : Array Lookup) : Circuit Goldilocks :=
  let width := lookupGroups ls.size h.gsize * 5
  ⟨⟨xs,zs,ls⟩,h.mainW,h.prepW,h.prepH,width,h.gsize,zs.size + width,h.maxDeg⟩

private theorem after_scan {m u : Mem} (keep : MemAgreeOn Widths.frame m u)
    (base : Nat) (addr : Hop3ProdRam.circMeta ≤ base) (i : Nat) :
    u (base+i) = m (base+i) := by
  apply keep
  unfold Widths.frame Widths.t Zeros.protectedRam StdRam.APP_BASE Hop3ProdRam.t Hop3ProdRam.tBase
  unfold Hop3ProdRam.circMeta at addr
  omega

private theorem scanned {m u : Mem} (keep : MemAgreeOn Widths.frame m u)
    (nodes : Nodes.Table m 0 n xs) : Nodes.Table u 0 n xs := by
  intro j hj
  obtain ⟨d,raw,lit⟩ := nodes j hj
  dsimp only
  rw [after_scan keep (Hop3ProdRam.nodeMeta + 0) (by decide)]
  exact ⟨d,Nodes.move_cell raw lit le_rfl (fun i _ => after_scan keep _ (by decide) i)⟩

/-- All three input pools start at offset zero for this circuit. -/
theorem First.checked {m u : Mem}
    (p : First m start key claim fri count h xs n zs user ls last)
    (keep : MemAgreeOn Widths.frame m u)
    (fit : lookupGroups ls.size h.gsize * 5 ≤ Hop3ProdRam.maxWidth)
    (checks : Widths.CheckedColumns u 0 xs.size (lookupGroups ls.size h.gsize * 5)) :
    Hop3CircuitRamInv u fri 0 (circuit h xs zs ls) h.prepIdxOpt h.lkpPrefRaw.toNat user := by
  obtain ⟨a,initial,same⟩ := p.header
  have parsed := initial.ready.header
  have cm := after_scan keep (Hop3ProdRam.circMeta + 16*0) (by decide)
  have early (i : Nat) (hi : i < 8 ∨ i = 12 ∨ i = 14 ∨ i = 15) :=
    (cm i).trans (same i (by omega) hi)
  have no : u (Hop3ProdRam.circMeta + 16*0 + CmOff.NODE_OFF) = cell 0 :=
    (early _ (by decide)).trans parsed.node_off
  have zo := (cm CmOff.ZERO_OFF).trans p.zeros.zero_off
  have lo := (cm CmOff.LKP_OFF).trans p.lookups.offset
  have offN : circNodeOff u 0 = 0 := by unfold circNodeOff; rw [no]; rfl
  have offZ : circZeroOff u 0 = 0 := by unfold circZeroOff; rw [zo]; rfl
  have offL : circLkpOff u 0 = 0 := by unfold circLkpOff; rw [lo]; rfl
  refine ⟨by rw [offN]; exact p.node_bound,by rw [offZ]; exact p.zeros.span,
    by rw [offL]; exact p.lookups.span,parsed.main_pos,parsed.main_le,parsed.prep_le,parsed.degree_lt,
    p.group_pos,p.group_le,p.prefix_bound,p.zeros.max_lt,rfl,fit,rfl,
    parsed.qd_bound,parsed.qd_width,?_,(early _ (by decide)).trans parsed.main,
    (early _ (by decide)).trans parsed.prep_width,(early _ (by decide)).trans parsed.prep_height,
    (early _ (by decide)).trans parsed.degree,(cm _).trans p.group,by rw [offN]; exact no,
    (cm _).trans p.count_cell,(cm _).trans p.prefix_cell,by rw [offZ]; exact zo,
    (cm _).trans p.zeros.zero_len,by rw [offL]; exact lo,(cm _).trans p.lookups.length,
    (cm _).trans p.zeros.max_cell,(early _ (by decide)).trans parsed.quotient,?_,?_,?_⟩
  · rcases parsed.prep with ⟨height,width,absent,_,_,idx,lg⟩ | ⟨width,height,l,r,idx,_,cellIdx,lg⟩
    · exact .inl ⟨height,width,absent,(early _ (by decide)).trans idx,(early _ (by decide)).trans lg⟩
    · exact .inr ⟨_,0,width,height,l,r,idx,by decide,
        (early _ (by decide)).trans cellIdx,(early _ (by decide)).trans lg⟩
  · rw [offN]
    exact checks.nodes_ok fit (scanned keep p.nodes)
  · rw [offZ]
    intro i hi
    obtain ⟨lim,atI⟩ := p.zeros.cells i hi
    exact ⟨lim,(after_scan keep (Hop3ProdRam.zeros + 0) (by decide) i).trans atI⟩
  · rw [offL]
    intro i hi
    have pref := p.prefix_bound.trans (by simpa only [Nat.zero_add] using p.node_bound)
    obtain ⟨off,bound,mult,tag,offset,len,args⟩ := p.lookups.lookup_ok pref i hi
    rw [after_scan keep (Hop3ProdRam.lkpMeta + 0) (by decide)]
    refine ⟨off,bound,mult,tag,offset,len,?_⟩
    intro j hj
    obtain ⟨lim,val⟩ := args j hj
    exact ⟨lim,(after_scan keep (Hop3ProdRam.lkpArgs + off)
      ((show Hop3ProdRam.circMeta ≤ Hop3ProdRam.lkpArgs by decide).trans (Nat.le_add_right _ _)) j).trans val⟩

/-- Packed inputs to the final degree checks. Retain the three actual
table cursors, the argument cursor, the ranked preprocessing cursor,
and the preceding decoded tables for later arithmetic. -/
structure Scanned (u : Mem) (start : Nat) (key claim : Digest64) (fri : FriParams)
    (count : Nat) (h : P1CircHeaderRes) (xs : Array (Node Goldilocks)) (n : Nat)
    (zs : Array Nat) (user : Nat) (ls : Array Lookup) (last : Nat) : Prop where
  live : Entry.Live u start key claim fri count
  verified : Hop3CircuitRamInv u fri 0 (circuit h xs zs ls) h.prepIdxOpt h.lkpPrefRaw.toNat user
  index : u (Hop3ProdRam.t 0) = cell 0
  firstNode : u (Hop3ProdRam.t 1) = cell 0
  const_next : u (Hop3ProdRam.t 2) = cell n
  zero_next : u (Hop3ProdRam.t 3) = cell zs.size
  lookup_next : u (Hop3ProdRam.t 4) = cell ls.size
  arg_next : u (Hop3ProdRam.t 5) = cell last
  ranked : u (Hop3ProdRam.t 6) = cell h.rankedNext
  user_tmp : u (Hop3ProdRam.t 13) = cell user
  num : u (Hop3ProdRam.t 10) = cell ls.size
  limit : u (Hop3ProdRam.t 12) = cell xs.size
  width : u (Hop3ProdRam.t 14) = cell (lookupGroups ls.size h.gsize * 5)
  earlier : ∃ b : Mem, First b start key claim fri count h xs n zs user ls last ∧
    MemAgreeOn Widths.frame b u

private theorem scan_result {m u : Mem}
    (p : First m start key claim fri count h xs n zs user ls last)
    (rank : m (Hop3ProdRam.t 6) = cell h.rankedNext)
    (fit : lookupGroups ls.size h.gsize * 5 ≤ Hop3ProdRam.maxWidth)
    (width : u (Hop3ProdRam.t 14) = cell (lookupGroups ls.size h.gsize * 5))
    (limit : u (Hop3ProdRam.t 12) = cell xs.size)
    (checks : Widths.CheckedColumns u 0 xs.size (lookupGroups ls.size h.gsize * 5))
    (app : MemAgreeOn Widths.frame m u) :
    Scanned u start key claim fri count h xs n zs user ls last := by
  have same (i : Nat) (small : i ≤ 10) : u (Hop3ProdRam.t i) = m (Hop3ProdRam.t i) := by
    apply app
    unfold Widths.frame Zeros.protectedRam Widths.t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
    omega
  have live := Tables.preserve_live (u := u) p.live (by
    intro i lo hi
    apply app
    refine ⟨lo,?_,?_,?_⟩ <;> change i < Hop3ProdRam.t 2 at hi <;>
      unfold Widths.t Hop3ProdRam.t <;> unfold Hop3ProdRam.t at hi <;> omega)
  exact ⟨live,p.checked app fit checks,(same _ (by decide)).trans p.index,
    (same _ (by decide)).trans p.cursor,(same _ (by decide)).trans p.const_next,
    (same _ (by decide)).trans (by simpa only [Nat.zero_add] using p.zeros.cursor),
    (same _ (by decide)).trans (by simpa only [Nat.zero_add] using p.lookups.cursor),
    (same _ (by decide)).trans p.lookups.arguments,(same _ (by decide)).trans rank,
    (app _ (by unfold Widths.frame Zeros.protectedRam; decide)).trans p.user_tmp,
    (same _ (by decide)).trans p.lookups.len_tmp,limit,width,m,p,app⟩

end Tables

/-- The entire first circuit scan uses only the startup invariant and
the executable check on this instruction array. -/
theorem ProductionRom.first_scanned (ok : ProductionRom.checkWidths prog = true) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1160 3022
      (fun s => Hop3StartupRamInv s.mem start key claim fri)
      (fun _ u => ∃ count h xs n zs user ls last,
        Tables.Scanned u.mem start key claim fri count h xs n zs user ls last) := by
  intro f s hp init run
  obtain ⟨g,m,hg,hm,pm,⟨num,hd,arr,nc,zs,user,ls,last,p⟩,rm⟩ :=
    ProductionRom.first_tables (start := start) (key := key) (claim := claim) (fri := fri)
      (Bool.and_eq_true_iff.mp ok).1 f s hp init run
  have cap := p.lookups.span
  rw [Nat.zero_add] at cap
  obtain ⟨j,u,hj,hu,pu,⟨fit,width,limit,checks,app⟩,ru⟩ :=
    ProductionRom.decode_widths (ci := 0) ok (by decide) p.node_bound p.group_pos p.group_le cap
      g m pm ⟨p.index,p.cursor,p.lookups.len_tmp,p.group,p.count_cell⟩ rm
  exact ⟨j,u,hj.trans hg,hm.trans hu,pu,
    ⟨num,hd,arr,nc,zs,user,ls,last,Tables.scan_result p p.ranked fit width limit checks app⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Tables.First.checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_scanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.first_scanned

end Cryptix.CertiWHIR.Exec.Hop3Rom

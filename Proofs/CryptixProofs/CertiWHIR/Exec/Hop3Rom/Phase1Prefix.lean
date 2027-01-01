import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Step
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Composed

/-! # Persistence of the checked production circuit tables

A circuit remains valid under any future memory that preserves the
metadata, node, literal, zero, lookup and argument cells allocated so far.
This allows the next iteration to overwrite scratch space and allocate
new entries in each pool independently.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Chunks (cell cm t Mem)
open private Nodes.move_cell from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Lookups.triple from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Lookups

variable {fri : FriParams} {start count n user last : Nat} {key claim : Digest64}
  {xs : Array (Node Goldilocks)} {zs : Array Nat} {ls : Array Lookup}
  {h : P1CircHeaderRes} {m u v : Mem} {p : Pos}

structure Item where
  circuit : Circuit Goldilocks
  prep : Option Nat
  prefixLen : Nat
  maxUser : Nat

def item (h : P1CircHeaderRes) (xs : Array (Node Goldilocks)) (zs : Array Nat)
    (ls : Array Lookup) (user : Nat) : Item :=
  ⟨Tables.circuit h xs zs ls,h.prepIdxOpt,h.lkpPrefRaw.toNat,user⟩

/-- The conclusion depends only on allocated slices, even for literal
and lookup rows that reference a different pool. -/
def Resident (m : Mem) (fri : FriParams) (p : Pos) (i : Nat) (entry : Item) : Prop :=
  ∀ v, MemAgreeOn (prior p) m v →
    Hop3CircuitRamInv v fri i entry.circuit entry.prep entry.prefixLen entry.maxUser

variable (step : Result m u start key claim fri count p h xs n zs user ls last)

private theorem prior_le (cn : p.consts ≤ n) (arg : p.arg ≤ last) {a : Nat}
    (allocated : prior p a) : prior (p.next h xs n zs ls last) a := by
  unfold prior at *
  simp only [Pos.next]
  omega

private theorem metadata {i : Nat} (small : i < 16) :
    prior (p.next h xs n zs ls last) (cm p.ci i) :=
  .inl (by simp only [cm,Pos.next]; omega)

private theorem value {i : Nat} (small : i < xs.size) :
    prior (p.next h xs n zs ls last) (Hop3ProdRam.nodeMeta+p.node+i) :=
  .inr (.inl (by simp only [Pos.next]; omega))

include step in
private theorem stored_nodes
    (app : MemAgreeOn (prior (p.next h xs n zs ls last)) u v) (j : Nat) (hj : j < xs.size) :
    ∃ d, NodeCellOk v (v (Hop3ProdRam.nodeMeta+p.node+j)) xs[j] d := by
  obtain ⟨d,raw,lit⟩ := step.nodes j hj
  have live := Nodes.move_cell (m' := v) raw lit le_rfl
    (fun b hb => app _ (.inr (.inr (.inl (by simp only [Pos.next]; omega)))))
  rw [app _ (value hj)]
  exact ⟨d,Nodes.decoded_checked live.1 step.fit (step.checks j hj)⟩

include step in
private theorem stored_lookups
    (app : MemAgreeOn (prior (p.next h xs n zs ls last)) u v) (j : Nat) (hj : j < ls.size) :
    LookupCellOk v (v (Hop3ProdRam.lkpMeta+p.lookup+j)) ls[j] := by
  obtain ⟨off,_,cap,mult,metaCell,values⟩ := step.lookups.cells j hj
  have pref := step.prefix_bound.trans ((Nat.le_add_left _ _).trans step.node_bound)
  rw [app _ (.inr (.inr (.inr (.inr (.inl (by simp only [Pos.next]; omega))))))]
  rw [← Nat.add_assoc] at metaCell
  rw [metaCell]
  refine ⟨off,cap.trans step.lookups.args_le,mult.trans_le pref,rfl,rfl,rfl,?_⟩
  intro i hi
  obtain ⟨lt,atI⟩ := values i hi
  exact ⟨lt.trans_le pref,(app _ (.inr (.inr (.inr (.inr (.inr
    (by simp only [Pos.next]; omega))))))).trans atI⟩

include step in
theorem Result.resident :
    Resident u fri (p.next h xs n zs ls last) p.ci (item h xs zs ls user) := by
  intro dest app
  obtain ⟨a,input,header⟩ := step.header
  have parsed := input.header
  have same (i : Nat) (small : i < 16) := app _ (metadata small)
  have early (i : Nat) (hi : i < 8 ∨ i = 12 ∨ i = 14 ∨ i = 15) :=
    (same i (by omega)).trans (header i (by omega) hi)
  have offN' := (early CmOff.NODE_OFF (by decide)).trans parsed.node_off
  have offZ' := (same CmOff.ZERO_OFF (by decide)).trans step.zeros.zero_off
  have offL' := (same CmOff.LKP_OFF (by decide)).trans step.lookups.offset
  have ordN : p.node < Goldilocks.order :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans step.node_bound) (by decide)
  have ordZ : p.zero < Goldilocks.order :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans step.zeros.span) (by decide)
  have ordL : p.lookup < Goldilocks.order :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans step.lookups.span) (by decide)
  have offN : circNodeOff dest p.ci = p.node := by
    change (dest (cm p.ci CmOff.NODE_OFF)).c0.toNat = _
    rw [offN']; exact gl_toNat_ofNat_of_lt ordN
  have offZ : circZeroOff dest p.ci = p.zero := by
    change (dest (cm p.ci CmOff.ZERO_OFF)).c0.toNat = _
    rw [offZ']; exact gl_toNat_ofNat_of_lt ordZ
  have offL : circLkpOff dest p.ci = p.lookup := by
    change (dest (cm p.ci CmOff.LKP_OFF)).c0.toNat = _
    rw [offL']; exact gl_toNat_ofNat_of_lt ordL
  refine ⟨by rw [offN]; exact step.node_bound,by rw [offZ]; exact step.zeros.span,
    by rw [offL]; exact step.lookups.span,parsed.main_pos,parsed.main_le,parsed.prep_le,
    parsed.degree_lt,parsed.group_pos,parsed.group_le,step.prefix_bound,step.zeros.max_lt,
    rfl,step.fit,rfl,parsed.qd_bound,parsed.qd_width,?_,
    (early _ (by decide)).trans parsed.main,(early _ (by decide)).trans parsed.prep_width,
    (early _ (by decide)).trans parsed.prep_height,(early _ (by decide)).trans parsed.degree,
    (early _ (by decide)).trans parsed.group,by rw [offN]; exact offN',?_,?_,
    by rw [offZ]; exact offZ',(same _ (by decide)).trans step.zeros.zero_len,
    by rw [offL]; exact offL',(same _ (by decide)).trans step.lookups.length,
    (same _ (by decide)).trans step.zeros.max_cell,(early _ (by decide)).trans parsed.quotient,
    ?_,?_,?_⟩
  · rcases parsed.prep with ⟨height,width,absent,_,_,idx,lg⟩ | ⟨width,height,l,r,idx,_,cellIdx,lg⟩
    · exact .inl ⟨height,width,absent,(early _ (by decide)).trans idx,(early _ (by decide)).trans lg⟩
    · have rankSmall := input.rank_bound.trans_lt (input.index_lt.trans_le input.live.ncirc_le)
      exact .inr ⟨_,p.rank,width,height,l,r,idx,rankSmall,
        (early _ (by decide)).trans cellIdx,(early _ (by decide)).trans lg⟩
  · change dest (cm p.ci CmOff.NODE_LEN) = cell xs.size
    rw [early _ (by decide),step.node_len]
    unfold cell
    rw [gl_ofNat_toNat]
    exact parsed.node_len
  · change dest (cm p.ci CmOff.LKP_PREF) = cell h.lkpPrefRaw.toNat
    rw [early _ (by decide)]
    unfold cell
    rw [gl_ofNat_toNat]
    exact parsed.lookup_pref
  · rw [offN]; exact stored_nodes step app
  · rw [offZ]
    intro i hi
    obtain ⟨small,atI⟩ := step.zeros.cells i hi
    have lt : i < zs.size := hi
    exact ⟨small,(app _ (.inr (.inr (.inr (.inl
      (by simp only [Pos.next]; omega)))))).trans atI⟩
  · rw [offL]; exact stored_lookups step app

structure Prefix (m : Mem) (fri : FriParams) (p : Pos) (items : Array Item) : Prop where
  size : items.size = p.ci
  rank : p.rank = 0 ↔ ∀ i (hi : i < items.size), (items[i]'hi).prep = none
  valid : ∀ i (hi : i < items.size), Resident m fri p i (items[i]'hi)

/-- No pool entries or preprocessing indices before the first circuit. -/
def initial : Pos := ⟨0,0,0,0,0,0,0⟩

theorem Prefix.empty : Prefix m fri initial #[] := by
  refine ⟨rfl,⟨fun _ i hi => ?_,fun _ => rfl⟩,fun i hi => ?_⟩ <;> simp at hi

include step in
private theorem position :
    h.rankedNext = 0 ↔ p.rank = 0 ∧ h.prepIdxOpt = none := by
  obtain ⟨_,input,_⟩ := step.header
  rcases input.header.prep with ⟨_,_,idx,_,eq,_⟩ | ⟨_,_,_,_,idx,eq,_⟩
  · simp [idx,eq]
  · simp [idx,eq]

include step in
theorem Prefix.advance {items : Array Item} (prefixOk : Prefix m fri p items) :
    Prefix u fri (p.next h xs n zs ls last) (items.push (item h xs zs ls user)) := by
  have len := prefixOk.size
  refine ⟨by rw [Array.size_push,len]; rfl,?_,?_⟩
  · change h.rankedNext = 0 ↔ _
    rw [position step,prefixOk.rank]
    constructor
    · rintro ⟨past,current⟩ j hj
      by_cases before : j < items.size
      · rw [Array.getElem_push_lt before]
        exact past j before
      · have eq : j = items.size := by rw [Array.size_push] at hj; omega
        subst j
        rw [Array.getElem_push_eq]
        exact current
    · intro allItems
      constructor
      · intro j hj
        have old := allItems j (by rw [Array.size_push]; omega)
        rwa [Array.getElem_push_lt hj] at old
      · have added := allItems items.size (by rw [Array.size_push]; omega)
        rw [Array.getElem_push_eq] at added
        exact added
  · intro j hj
    by_cases before : j < items.size
    · rw [Array.getElem_push_lt before]
      intro dest agree
      apply prefixOk.valid j before dest
      intro a ha
      exact (agree a (prior_le step.const_le step.arg_le ha)).trans (step.keep a ha)
    · have eq : j = items.size := by rw [Array.size_push] at hj; omega
      subst j
      rw [Array.getElem_push_eq,len]
      exact step.resident

/-- System and key metadata are constructed by mapping the very same
ordered array. The padding defaults in the hash interface are never used
at an in-bounds circuit index. -/
def system (items : Array Item) (fri : FriParams) (commit : Option Digest64) :
    System Goldilocks Digest64 :=
  ⟨items.map Item.circuit,commit,items.map Item.prep,fri,32 - fri.logBlowup⟩

def keyMeta (items : Array Item) : V7VkDigestMeta :=
  ⟨items.map Item.prefixLen,items.map Item.maxUser⟩

theorem Prefix.circuit {items : Array Item} (prefixOk : Prefix m fri p items)
    (same : MemAgreeOn (prior p) m u) (commit : Option Digest64) (i : Nat)
    (hi : i < (system items fri commit).circuits.size) :
    Hop3CircuitRamInv u fri i ((system items fri commit).circuits[i]'hi)
      ((system items fri commit).preprocessedIndices.getD i none)
      ((keyMeta items).lookupPrefixLens.getD i ((system items fri commit).circuits[i]'hi).graph.nodes.size)
      ((keyMeta items).userMaxes.getD i 0) := by
  have lt : i < items.size := by simpa [system] using hi
  simpa [system,keyMeta,Array.getD,lt] using prefixOk.valid i lt u same

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Result.resident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Result.resident

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prefix.empty

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prefix.advance

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prefix.circuit

end Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep

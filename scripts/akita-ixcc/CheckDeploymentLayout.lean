import CheckV7KeyDecoded
import Cryptix.CertiFRI.Stark.Admissible

/-!
# Fixed-key checks enforced by the transparent v7 decoder

Validate the two early-return loops used by the Ix verifier. The
compiler context check protects a sufficiently long plain prefix
for every lookup. The trailer check links missing indices to zero
fixed height, which requires zero fixed width in a validated circuit.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark.V7PureVerifier
open private validateV7Circuit trailer64Ok v7KeyCircuitToCircuit
  from Ix.Cert.MultiStark.V7PureVerifier

private theorem iter {α : Type} (P : Nat → Prop)
    {step : Nat → Option Bool × α → Id (ForInStep (Option Bool × α))}
    {finish : Option Bool × α → Id Bool}
    (fails : ∀ s, finish (some false,s) = false)
    (one : ∀ i s, (∃ r, step i s = .done (some false,r)) ∨
      (P i ∧ ∃ r, step i s = .yield r))
    (is : List Nat) (s : Option Bool × α)
    (success : (forIn (m := Id) is s step >>= finish).run = true) :
    ∀ i ∈ is, P i := by
  induction is generalizing s with
  | nil => simp
  | cons i tail ih =>
    rw [List.forIn_cons] at success
    rcases one i s with ⟨r,h⟩ | ⟨p,r,h⟩
    · rw [h] at success
      exact Bool.false_ne_true ((fails r).symm.trans success) |>.elim
    · rw [h] at success
      intro j mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact p
      · exact ih r success j mem

private theorem loop {α : Type} {n : Nat}
    {step : Nat → Option Bool × α → Id (ForInStep (Option Bool × α))}
    {finish : Option Bool × α → Id Bool} {s : Option Bool × α}
    (P : Nat → Prop)
    (success : (forIn (m := Id) [:n] s step >>= finish).run = true)
    (fails : ∀ t, finish (some false,t) = false)
    (one : ∀ i t, (∃ r, step i t = .done (some false,r)) ∨
      (P i ∧ ∃ r, step i t = .yield r)) :
    ∀ i < n, P i := by
  have size : [:n].size = n := by simp [Std.Legacy.Range.size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range',size] at success
  exact fun i hi => iter P fails one _ _ success i (List.mem_range'_1.mpr ⟨Nat.zero_le _,
    Nat.zero_add _ ▸ hi⟩)

private theorem context {c : KeyCircuit} (ok : c.contextsOk = true) :
    ∀ i < c.lookupPrefixLen, ∀ nd, c.graph.nodes[i]? = some nd →
      Admissible.nodeIsPlain nd = true := by
  unfold KeyCircuit.contextsOk at ok
  refine loop (fun i => ∀ nd, c.graph.nodes[i]? = some nd →
    Admissible.nodeIsPlain nd = true) ok (fun _ => rfl) ?_
  intro i t
  cases hx : c.graph.nodes[i]? with
  | none => exact Or.inr ⟨by simp,_,rfl⟩
  | some nd =>
    cases nd with
    | var col =>
      by_cases h : col.source = .stage2
      · exact Or.inl ⟨(),by simp [h];rfl⟩
      · exact Or.inr ⟨by simp [Admissible.nodeIsPlain,h],(none,()),by simp [h];rfl⟩
    | pub | isFirstRow | isLastRow | isTransition => exact Or.inl ⟨_,rfl⟩
    | _ => exact Or.inr ⟨by simp [Admissible.nodeIsPlain],_,rfl⟩

private theorem trailer {cs : Array KeyCircuit} {root : Option Digest64}
    {indices : Array (Option Nat)} (ok : trailer64Ok cs root indices = true) :
    ∀ i < cs.size, indices.getD i none = none → (cs.getD i default).preprocessedHeight = 0 := by
  unfold trailer64Ok at ok
  split at ok
  · cases ok
  refine loop (fun i => indices.getD i none = none →
    (cs.getD i default).preprocessedHeight = 0) ok (fun _ => rfl) ?_
  intro i t
  cases hi : indices.getD i none with
  | none =>
    by_cases h : (cs.getD i default).preprocessedHeight = 0
    · exact Or.inr ⟨fun _ => h,(none,t.2),by rw [h];rfl⟩
    · exact Or.inl ⟨t.2,by simp only [bne_iff_ne,ite_eq_left h];rfl⟩
  | some v =>
    dsimp only
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨by simp,_,rfl⟩

private theorem preLe {c : KeyCircuit} (ok : c.contextsOk = true)
    (len : c.lookupPrefixLen ≤ c.graph.nodes.size) (i : Nat) :
    c.lookupPrefixLen ≤ Admissible.plainPrefixLen.go c.graph.nodes i := by
  rw [Admissible.plainPrefixLen.go]
  split
  · next hi =>
    split
    · exact preLe ok len (i + 1)
    · next bad =>
      exact Nat.le_of_not_lt fun lt => bad (context ok i lt _ (Array.getElem?_eq_getElem hi))
  · exact len
termination_by c.graph.nodes.size - i

private theorem lookups {c : KeyCircuit} (ok : c.contextsOk = true)
    (len : c.lookupPrefixLen ≤ c.graph.nodes.size)
    (roots : c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) = true) :
    Admissible.circuitLookupsPlainOk (v7KeyCircuitToCircuit c) = true := by
  have k := preLe ok len 0
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro l mem
  have each := List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp roots l mem)
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,Array.all_eq_true_iff_forall_mem.mpr ?_⟩
  · exact Nat.lt_of_lt_of_le (of_decide_eq_true (each _ (List.mem_cons_self ..))) k
  · intro a ha
    exact decide_eq_true (Nat.lt_of_lt_of_le
      (of_decide_eq_true (each _ (List.mem_cons_of_mem _ (Array.mem_toList_iff.mpr ha)))) k)

private theorem passes {p : Prop} [Decidable p] {x : Option Nat} {y : Nat} :
    (if p then none else x) = some y ↔ ¬p ∧ x = some y := by split <;> simp_all

private theorem prep_pass {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    {x : Option Nat} {y : Nat} :
    (if p then (if q then none else x) else (if r then none else x)) = some y ↔
      (p → ¬q) ∧ (¬p → ¬r) ∧ x = some y := by
  by_cases h : p <;> simp [h]

private theorem validated {c : KeyCircuit} {d m : Nat}
    (ok : validateV7Circuit d false c = some m) :
    0 < c.mainWidth ∧
    (c.preprocessedHeight = 0 → c.preprocessedWidth = 0) ∧
    Admissible.circuitLookupsPlainOk (v7KeyCircuitToCircuit c) = true := by
  unfold validateV7Circuit at ok
  simp only [bind,Option.bind_none,passes,prep_pass,Option.bind_eq_some_iff,beq_iff_eq,
    bne_iff_ne,ne_eq,not_not,Bool.not_eq_true',Bool.not_eq_false,decide_eq_true_eq] at ok
  obtain ⟨main,prep,_,_,len,_,_,_,_,roots,ok,_⟩ := ok
  exact ⟨Nat.pos_of_ne_zero main,prep,lookups ok len roots⟩

private theorem list_ok {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp h
    intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,hy⟩
    · exact ih yes c mem

private theorem circuit_ok {cs : Array KeyCircuit} {ms : Array Nat} {d : Nat}
    (ok : cs.mapM (validateV7Circuit d false) = some ms) :
    ∀ c ∈ cs, 0 < c.mainWidth ∧
      (c.preprocessedHeight = 0 → c.preprocessedWidth = 0) ∧
      Admissible.circuitLookupsPlainOk (v7KeyCircuitToCircuit c) = true := by
  rw [Array.mapM_eq_mapM_toList] at ok
  obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp ok
  intro c mem
  obtain ⟨_,yes⟩ := list_ok read c (Array.mem_toList_iff.mpr mem)
  exact validated yes

open private digest64Dec keyCommit64Dec v7VkDigestPreimage
  from Ix.Cert.MultiStark.V7PureVerifier

attribute [local irreducible] u16 digest64Dec many keyCommit64Dec validateV7Circuit
  v7VkDigestPreimage trailer64Ok v7KeyCircuitToCircuit

private theorem decoded_circuits {vk : ByteArray} {k : DecodedV7Key}
    (read : decodeV7Key vk = some k) :
    ∃ (cs : Array KeyCircuit) (maxes : Array Nat),
      cs.mapM (validateV7Circuit k.sys.fri.logBlowup false) = some maxes ∧
      k.sys.circuits = cs.map v7KeyCircuitToCircuit ∧
      trailer64Ok cs k.sys.preprocessedCommit k.sys.preprocessedIndices = true := by
  unfold decodeV7Key at read
  have h := run_success read
  -- Version, extension degree and batching checks, then the digest.
  iterate 7 obtain ⟨_,_,_,h⟩ := bind_eq_some_inv h
  obtain ⟨lb,_,_,h⟩ := bind_eq_some_inv h
  -- Remaining parameter words, floor check and circuit count.
  iterate 10 obtain ⟨_,_,_,h⟩ := bind_eq_some_inv h
  obtain ⟨cs,_,_,h⟩ := bind_eq_some_inv h
  obtain ⟨_,_,_,h⟩ := bind_eq_some_inv h
  obtain ⟨_,_,_,h⟩ := bind_eq_some_inv h
  dsimp only at h
  cases yes : cs.mapM (validateV7Circuit lb false) with
  | none =>
    rw [yes] at h
    exact (fail_ne_some h).elim
  | some ms =>
    rw [yes] at h
    obtain ⟨ok,finish⟩ := ensure_success h
    rw [(Prod.mk.inj (pure_eq_some_inv finish)).1]
    exact ⟨cs,ms,yes,rfl,(Bool.and_eq_true_iff.mp ok).2⟩

/-- Circuit shape and plain lookup dependencies follow from decoding.
The height ceiling is checked separately by the selected policy. -/
theorem layout {vk : ByteArray} {k : DecodedV7Key} (read : decodeV7Key vk = some k) :
    Admissible.mainWidthOk k.sys = true ∧ Admissible.fixedOk k.sys = true ∧
    Admissible.lookupsPlainOk k.sys = true := by
  obtain ⟨cs,_,valid,eq,trail⟩ := decoded_circuits read
  have each := circuit_ok valid
  refine ⟨?_,?_,?_⟩
  · rw [Admissible.mainWidthOk,eq,Array.all_eq_true_iff_forall_mem]
    intro d mem
    obtain ⟨c,hc,rfl⟩ := Array.mem_map.mp mem
    apply decide_eq_true
    rw [v7KeyCircuitToCircuit]
    exact (each c hc).1
  · rw [Admissible.fixedOk,eq,Array.size_map,List.all_eq_true]
    intro i mem
    have hi := List.mem_range.mp mem
    cases idx : k.sys.preprocessedIndices.getD i none with
    | some v => rfl
    | none =>
      have h := trailer trail i hi idx
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi] at h
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_map,Array.getElem?_eq_getElem hi]
      change ((v7KeyCircuitToCircuit cs[i]).preprocessedWidth == 0) = true
      rw [v7KeyCircuitToCircuit]
      exact beq_iff_eq.mpr ((each cs[i] (Array.getElem_mem hi)).2.1 h)
  · rw [Admissible.lookupsPlainOk,eq,Array.all_eq_true_iff_forall_mem]
    intro d mem
    obtain ⟨c,hc,rfl⟩ := Array.mem_map.mp mem
    exact (each c hc).2.2

end Ix.Cert.Akita.V7Key

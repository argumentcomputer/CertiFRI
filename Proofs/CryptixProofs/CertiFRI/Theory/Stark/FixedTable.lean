import CryptixProofs.CertiFRI.Refines
import CryptixProofs.CertiFRI.Theory.Stark.LookupRoles

/-!
# Distinct entries of a table on the fixed trace

A table whose entries are on the fixed (preprocessed) trace is data of the
verifying key: on each row its receivers send messages built from constants
and the fixed columns of that row. Whether the entries are pairwise distinct
is then a computation on the key, which this file performs, with a proof that
it gives the hypothesis of the distinct-entry case of table balance
(`TableBalanceBy.sent_eq_received_of_nodup`, `BalanceReceiver.lean`).

## Contents

* `nodeFixed`, `sweepFixed`: the sweep of a graph in the executable field on
  one row of the fixed trace, for nodes built from constants and fixed
  columns of the current row by sums, differences, products and negations;
  nothing for the other nodes. `getD_sweepFixed`: on a row whose fixed
  columns are the images of that row, a node with a value has the image of
  that value.
* `fixedRecvMsgs c recv fixed`: the messages of the receivers of `c`, row by
  row of the fixed trace `fixed`. `fixedTableOk c recv fixed`: every argument
  of every receiver has a value on every row, and these messages are pairwise
  distinct under the equality test of the field.
* `nodup_receivers_circuitMsgsT`: if the check passes, the receivers of the
  circuit on its first `n ≤ |fixed|` rows, on rows whose fixed columns are the
  images of the rows of `fixed`, send pairwise distinct messages.

## Assumptions

The fixed trace `fixed` (row by row) is an input of the check, as it is data of
the key. The decoded fixed columns of a proof are polynomials read off the
committed rows under the key's commitment to the fixed traces; that their
values on the rows of the trace domain are the images of the key's fixed trace
is a property of that commitment, and it is the hypothesis `hrows` here.

The check compares all pairs of messages: its cost is quadratic in the number
of rows times receivers.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark

variable {F K : Type} [FieldOps F]

/-! ## The sweep on a row of the fixed trace -/

section Sweep

/-- The value of one node in the executable field on a row of the fixed trace,
given the values `buf` of the nodes before it: a constant, a fixed column of
the current row, or a sum, difference, product or negation of nodes with a
value. Nothing for the other nodes. -/
def nodeFixed (row : Array F) (buf : Array (Option F)) : Node F → Option F
  | .const c => some c
  | .var col => if col.source = .preprocessed ∧ col.next = false then row[col.index]? else none
  | .add a b =>
    match buf.getD a none, buf.getD b none with
    | some x, some y => some (x + y)
    | _, _ => none
  | .sub a b =>
    match buf.getD a none, buf.getD b none with
    | some x, some y => some (x - y)
    | _, _ => none
  | .mul a b =>
    match buf.getD a none, buf.getD b none with
    | some x, some y => some (x * y)
    | _, _ => none
  | .neg a => (buf.getD a none).map fun x => -x
  | .pub _ => none
  | .isFirstRow => none
  | .isLastRow => none
  | .isTransition => none

/-- The values of all nodes on a row of the fixed trace, first to last. -/
def sweepFixed (nodes : Array (Node F)) (row : Array F) : Array (Option F) :=
  nodes.foldl (fun buf node => buf.push (nodeFixed row buf node)) #[]

variable [Field K] (r : Refines F K)

/-- Two operands with values give images of their values. -/
private theorem rel₂ {o₁ o₂ : Option F} {y₁ y₂ : K} (h₁ : ∀ x, o₁ = some x → y₁ = r.toModel x)
    (h₂ : ∀ x, o₂ = some x → y₂ = r.toModel x) (f : F → F → F) (g : K → K → K)
    (hfg : ∀ a b, r.toModel (f a b) = g (r.toModel a) (r.toModel b)) :
    ∀ x, (match o₁, o₂ with
      | some a, some b => some (f a b)
      | _, _ => none) = some x → g y₁ y₂ = r.toModel x := by
  intro x hx
  cases o₁ with
  | none => cases hx
  | some a =>
    cases o₂ with
    | none => cases hx
    | some b =>
      obtain rfl := Option.some.inj hx
      rw [hfg, h₁ a rfl, h₂ b rfl]

/-- **The sweep on a row of the fixed trace is sound.** On a row whose fixed
columns of the current row are the images of `row`, a node to which
`sweepFixed` gives a value has the image of that value. -/
theorem getD_sweepFixed (nodes : Array (Node F)) (row : Array F) {v : RowValues K}
    (hrow : v.preprocessed = row.map r.toModel) {i : ℕ} {x : F}
    (h : (sweepFixed nodes row).getD i none = some x) :
    (sweep r.toModel nodes v).getD i 0 = r.toModel x := by
  rw [sweepFixed, ← Array.foldl_toList] at h
  rw [sweep, ← Array.foldl_toList]
  refine getD_foldl_push_rel (nodeFixed row) (fun buf node => nodeVal r.toModel v buf node)
    (fun o y => ∀ x, o = some x → y = r.toModel x) none 0 (fun A B node _ hAB => ?_)
    nodes.toList #[] #[] rfl (fun j x hx => by simp [Array.getD_eq_getD_getElem?] at hx) i x h
  cases node with
  | const c => intro x hx; obtain rfl := Option.some.inj hx; rfl
  | var col =>
    intro x hx
    simp only [nodeFixed] at hx
    split at hx
    · next hc =>
      obtain ⟨source, next, index⟩ := col
      obtain ⟨rfl, rfl⟩ := hc
      simp only [nodeVal, varVal, hrow, Array.getD_eq_getD_getElem?, Array.getElem?_map, hx,
        Option.map_some, Option.getD_some]
    · cases hx
  | add a b => exact rel₂ r (hAB a) (hAB b) (· + ·) (· + ·) r.map_add
  | sub a b => exact rel₂ r (hAB a) (hAB b) (· - ·) (· - ·) r.map_sub
  | mul a b => exact rel₂ r (hAB a) (hAB b) (· * ·) (· * ·) r.map_mul
  | neg a =>
    intro x hx
    simp only [nodeFixed] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [nodeVal, hAB a y hy, r.map_neg]
  | pub _ => intro x hx; cases hx
  | isFirstRow => intro x hx; cases hx
  | isLastRow => intro x hx; cases hx
  | isTransition => intro x hx; cases hx

end Sweep

/-! ## The check -/

section Check

/-- Equality of two lists under the equality test of their entries. -/
def listBeq : List F → List F → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && listBeq as bs
  | _, _ => false

/-- The members of a list are pairwise distinct under a test. -/
def distinctB {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | x :: l => l.all (fun y => !eq x y) && distinctB eq l

/-- The value of an argument of a receiver on a row of the fixed trace; zero if
it has none. -/
def fixedArg (nodes : Array (Node F)) (row : Array F) (a : ℕ) : F :=
  ((sweepFixed nodes row).getD a none).getD 0

/-- The messages of the receivers of a circuit, row by row of the fixed trace
`fixed`, in the order of the lookups. -/
def fixedRecvMsgs (c : Circuit F) (recv : Lookup → Bool) (fixed : Array (Array F)) :
    List (List F) :=
  fixed.toList.flatMap fun row =>
    (c.graph.lookups.toList.filter recv).map fun l =>
      l.args.toList.map (fixedArg c.graph.nodes row)

/-- **The check that the entries of a fixed table are distinct.** Every
argument of every receiver of the circuit has a value on every row of the
fixed trace, and the messages of the receivers over all rows are pairwise
distinct under the equality test of the field. -/
def fixedTableOk (c : Circuit F) (recv : Lookup → Bool) (fixed : Array (Array F)) :
    Bool :=
  fixed.all (fun row => (c.graph.lookups.filter recv).all fun l =>
      l.args.all fun a => ((sweepFixed c.graph.nodes row).getD a none).isSome) &&
    distinctB listBeq (fixedRecvMsgs c recv fixed)

variable [Field K] (r : Refines F K)

/-- Lists with the same images pass the equality test. -/
private theorem listBeq_of_map_eq : ∀ {a b : List F}, a.map r.toModel = b.map r.toModel →
    listBeq a b = true
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [listBeq, Bool.and_eq_true]
    exact ⟨(r.beq_iff x y).mpr h.1, listBeq_of_map_eq h.2⟩

/-- Lists pairwise distinct under the test have pairwise distinct images. -/
private theorem nodup_map_of_distinctB : ∀ {l : List (List F)}, distinctB listBeq l = true →
    (l.map fun m => m.map r.toModel).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [distinctB, Bool.and_eq_true, List.all_eq_true] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, nodup_map_of_distinctB h.2⟩
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
    have := h.1 y hy
    rw [listBeq_of_map_eq r hxy.symm] at this
    cases this

/-- **Distinct entries of a fixed table.** If the circuit passes
`fixedTableOk` on the fixed trace `fixed`, then on `n ≤ |fixed|` rows whose
fixed columns of the current row are the images of the rows of `fixed`, the
messages its receivers send are pairwise distinct. -/
theorem nodup_receivers_circuitMsgsT {c : Circuit F} {recv : Lookup → Bool}
    {fixed : Array (Array F)} (hok : fixedTableOk c recv fixed = true) (rows : ℕ → RowValues K)
    {n : ℕ} (hn : n ≤ fixed.size)
    (hrows : ∀ i < n, (rows i).preprocessed = (fixed.getD i #[]).map r.toModel) :
    ((receiversOf (circuitMsgsT r.toModel c recv rows n)).map Prod.snd).Nodup := by
  rw [fixedTableOk, Bool.and_eq_true] at hok
  have hsome := Array.all_eq_true_iff_forall_mem.mp hok.1
  -- The messages of the receivers on the first `n` rows.
  set g : ℕ → List (List F) := fun i =>
    (c.graph.lookups.toList.filter recv).map fun l =>
      l.args.toList.map (fixedArg c.graph.nodes (fixed.getD i #[])) with hg
  have hmsgs : (receiversOf (circuitMsgsT r.toModel c recv rows n)).map Prod.snd =
      ((List.range n).flatMap g).map fun m => m.map r.toModel := by
    rw [circuitMsgsT, receiversOf_flatMap, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hrow : fixed.getD i #[] ∈ fixed := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      exact Array.getElem_mem _
    simp only [receiversOf, List.filter_map, List.map_map, hg]
    refine List.map_congr_left fun l hl => ?_
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have hl' := List.mem_filter.mp hl
    have hall := Array.all_eq_true_iff_forall_mem.mp (hsome _ hrow) l
      (Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp hl'.1, hl'.2⟩)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      (Array.all_eq_true_iff_forall_mem.mp hall a (Array.mem_toList_iff.mp ha))
    simp only [Function.comp_apply, fixedArg, hx, Option.getD_some]
    exact getD_sweepFixed r c.graph.nodes _ (hrows i hi') hx
  -- They are among the messages the check compares.
  have hfixed : fixed.toList = (List.range fixed.size).map fun i => fixed.getD i #[] := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp at h₁
    simp [h₁]
  have hsub : ((List.range n).flatMap g).Sublist (fixedRecvMsgs c recv fixed) := by
    rw [fixedRecvMsgs, hfixed, List.flatMap_map]
    exact (List.range_sublist.mpr hn).flatMap g
  rw [hmsgs]
  exact (nodup_map_of_distinctB r hok.2).sublist (hsub.map _)

end Check

end Cryptix.CertiFRI.Stark.Model

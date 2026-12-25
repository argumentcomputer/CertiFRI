import CryptixProofs.CertiFRI.Theory.Stark.Graph

/-!
# The value of one node of a sweep

`sweep` (`Graph.lean`) evaluates the nodes of a graph first to last, each on
the values of the nodes before it. This file gives the value of one node in
terms of the values of the nodes it reads, when these come before it, and a
transfer principle for analyses that run the same sweep over another type of
values.

## Contents

* `getD_sweep_eq_nodeVal`: the value of node `i` is `nodeVal` of the node on
  a buffer that agrees with the sweep below `i` and holds nothing from `i`
  on.
* `getD_sweep_const`, `getD_sweep_var`, `getD_sweep_add`, `getD_sweep_sub`,
  `getD_sweep_mul`, `getD_sweep_neg`: the value of a node by its kind, for
  operands before it.
* `getD_foldl_push_rel`: if one step of an analysis is related to one step of
  the evaluation whenever the buffers are related at every position, the two
  sweeps are related at every position.
-/

namespace Cryptix.CertiFRI.Stark.Model

variable {F R : Type}

/-- A read of a buffer after a push: the pushed value at the old size, the old
read elsewhere. -/
private theorem getD_push_eq {α : Type} (buf : Array α) (x d : α) (i : ℕ) :
    (buf.push x).getD i d = if i = buf.size then x else buf.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- A fold that pushes one value per element keeps the buffer it starts from. -/
private theorem getD_foldl_push_of_lt {α β : Type} (g : Array β → α → β) (l : List α)
    (buf : Array β) (d : β) {i : ℕ} (hi : i < buf.size) :
    (l.foldl (fun buf x => buf.push (g buf x)) buf).getD i d = buf.getD i d := by
  induction l generalizing buf with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih _ (by rw [Array.size_push]; omega), getD_push_eq,
      ite_eq_right (by omega)]

/-- The value a fold that pushes one value per element pushes for the element
at position `j`: the step applied to a buffer of the values before it. -/
private theorem getD_foldl_push_step {α β : Type} (g : Array β → α → β) (l : List α)
    (buf : Array β) (d : β) (j : ℕ) {x : α} (hx : l[j]? = some x) :
    ∃ B : Array β, B.size = buf.size + j ∧
      (∀ a < buf.size + j,
        B.getD a d = (l.foldl (fun buf x => buf.push (g buf x)) buf).getD a d) ∧
      (l.foldl (fun buf x => buf.push (g buf x)) buf).getD (buf.size + j) d = g B x := by
  induction l generalizing buf j with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      obtain rfl : y = x := by simpa using hx
      refine ⟨buf, rfl, fun a ha => ?_, ?_⟩
      · rw [getD_foldl_push_of_lt g l _ d (by rw [Array.size_push]; omega), getD_push_eq,
          ite_eq_right (by omega)]
      · rw [Nat.add_zero, getD_foldl_push_of_lt g l _ d (by rw [Array.size_push]; omega),
          getD_push_eq, ite_eq_left rfl]
    | succ j =>
      rw [List.getElem?_cons_succ] at hx
      obtain ⟨B, hB, hagree, hval⟩ := ih (buf.push (g buf y)) j hx
      rw [Array.size_push] at hB hagree hval
      exact ⟨B, by omega, fun a ha => hagree a (by omega), by rw [← hval]; congr 1; omega⟩

section Ring

variable [CommRing R]

/-- **The value of one node.** The value of node `i` of a sweep is the value of
the node on a buffer of size `i` that agrees with the sweep below `i`. -/
theorem getD_sweep_eq_nodeVal (ι : F → R) (nodes : Array (Node F)) (v : RowValues R) {i : ℕ}
    {node : Node F} (h : nodes[i]? = some node) :
    ∃ B : Array R, B.size = i ∧ (∀ a < i, B.getD a 0 = (sweep ι nodes v).getD a 0) ∧
      (sweep ι nodes v).getD i 0 = nodeVal ι v B node := by
  rw [sweep, ← Array.foldl_toList]
  have h' : nodes.toList[i]? = some node := by rw [Array.getElem?_toList]; exact h
  obtain ⟨B, hB, hagree, hval⟩ :=
    getD_foldl_push_step (fun buf node => nodeVal ι v buf node) nodes.toList #[] 0 i h'
  rw [Array.size_empty, Nat.zero_add] at hB hagree hval
  exact ⟨B, hB, hagree, hval⟩

/-- A read of a buffer of size `i` that agrees with the sweep below `i`, at a
position below `i`. -/
private theorem getD_of_agree {ι : F → R} {nodes : Array (Node F)} {v : RowValues R} {i a : ℕ}
    {B : Array R} (hagree : ∀ a < i, B.getD a 0 = (sweep ι nodes v).getD a 0) (ha : a < i) :
    B.getD a 0 = (sweep ι nodes v).getD a 0 :=
  hagree a ha

/-- The value of a constant node. -/
theorem getD_sweep_const (ι : F → R) (nodes : Array (Node F)) (v : RowValues R) {i : ℕ}
    {c : F} (h : nodes[i]? = some (.const c)) : (sweep ι nodes v).getD i 0 = ι c := by
  obtain ⟨B, -, -, hval⟩ := getD_sweep_eq_nodeVal ι nodes v h
  exact hval

/-- The value of a column node. -/
theorem getD_sweep_var (ι : F → R) (nodes : Array (Node F)) (v : RowValues R) {i : ℕ}
    {col : ColRef} (h : nodes[i]? = some (.var col)) :
    (sweep ι nodes v).getD i 0 = varVal v col := by
  obtain ⟨B, -, -, hval⟩ := getD_sweep_eq_nodeVal ι nodes v h
  exact hval

/-- The value of a sum of nodes before it. -/
theorem getD_sweep_add (ι : F → R) (nodes : Array (Node F)) (v : RowValues R) {i a b : ℕ}
    (h : nodes[i]? = some (.add a b)) (ha : a < i) (hb : b < i) :
    (sweep ι nodes v).getD i 0 = (sweep ι nodes v).getD a 0 + (sweep ι nodes v).getD b 0 := by
  obtain ⟨B, -, hagree, hval⟩ := getD_sweep_eq_nodeVal ι nodes v h
  rw [hval, nodeVal, getD_of_agree hagree ha, getD_of_agree hagree hb]

/-- The value of a difference of nodes before it. -/
theorem getD_sweep_sub (ι : F → R) (nodes : Array (Node F)) (v : RowValues R) {i a b : ℕ}
    (h : nodes[i]? = some (.sub a b)) (ha : a < i) (hb : b < i) :
    (sweep ι nodes v).getD i 0 = (sweep ι nodes v).getD a 0 - (sweep ι nodes v).getD b 0 := by
  obtain ⟨B, -, hagree, hval⟩ := getD_sweep_eq_nodeVal ι nodes v h
  rw [hval, nodeVal, getD_of_agree hagree ha, getD_of_agree hagree hb]

/-- The value of a product of nodes before it. -/
theorem getD_sweep_mul (ι : F → R) (nodes : Array (Node F)) (v : RowValues R) {i a b : ℕ}
    (h : nodes[i]? = some (.mul a b)) (ha : a < i) (hb : b < i) :
    (sweep ι nodes v).getD i 0 = (sweep ι nodes v).getD a 0 * (sweep ι nodes v).getD b 0 := by
  obtain ⟨B, -, hagree, hval⟩ := getD_sweep_eq_nodeVal ι nodes v h
  rw [hval, nodeVal, getD_of_agree hagree ha, getD_of_agree hagree hb]

/-- The value of the negation of a node before it. -/
theorem getD_sweep_neg (ι : F → R) (nodes : Array (Node F)) (v : RowValues R) {i a : ℕ}
    (h : nodes[i]? = some (.neg a)) (ha : a < i) :
    (sweep ι nodes v).getD i 0 = -(sweep ι nodes v).getD a 0 := by
  obtain ⟨B, -, hagree, hval⟩ := getD_sweep_eq_nodeVal ι nodes v h
  rw [hval, nodeVal, getD_of_agree hagree ha]

end Ring

/-! ## Analyses that follow the sweep -/

/-- **Transfer along a sweep.** Two folds over the same list that push one
value per element, from buffers of the same size related at every position
(reads past the end giving the defaults `da` and `db`), stay
related at every position when each step relates the pushed values whenever
the buffers are related at every position. -/
theorem getD_foldl_push_rel {α β γ : Type} (g : Array α → γ → α) (h : Array β → γ → β)
    (Rel : α → β → Prop) (da : α) (db : β)
    (hstep : ∀ (A : Array α) (B : Array β) (x : γ), A.size = B.size →
      (∀ i, Rel (A.getD i da) (B.getD i db)) → Rel (g A x) (h B x))
    (l : List γ) (A : Array α) (B : Array β) (hsize : A.size = B.size)
    (hAB : ∀ i, Rel (A.getD i da) (B.getD i db)) (i : ℕ) :
    Rel ((l.foldl (fun A x => A.push (g A x)) A).getD i da)
      ((l.foldl (fun B x => B.push (h B x)) B).getD i db) := by
  induction l generalizing A B with
  | nil => exact hAB i
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ (by rw [Array.size_push, Array.size_push, hsize]) fun j => ?_
    rw [getD_push_eq, getD_push_eq, hsize]
    split
    · exact hstep A B x hsize hAB
    · exact hAB j

/-- A read past the end of a buffer gives the default. -/
theorem getD_of_size_le {α : Type} (A : Array α) (d : α) {i : ℕ} (hi : A.size ≤ i) :
    A.getD i d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hi, Option.getD_none]

end Cryptix.CertiFRI.Stark.Model

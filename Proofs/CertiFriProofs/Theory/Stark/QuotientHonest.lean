import Mathlib
import CertiFriProofs.Theory.Stark.Check

/-!
# The honest quotient of one circuit

When the constraints of a circuit vanish on every row of a trace domain of
order `n = 2 ^ k`, the folded constraints `compPoly` vanish on the domain and
are the vanishing polynomial `X ^ n - 1` times a quotient `Q`. If moreover the
folded constraints have degree below `(quotientDegree + 1) * n`, then `Q` has
degree below `quotientDegree * n`, so it splits into `quotientDegree` chunks of
degree below `n`: `Q = ∑ i, X ^ (n * i) * chunk_i`. Each chunk is written in
coordinates in the basis of the extension, one column per coordinate. With
these columns as the quotient, `compPoly` is the vanishing polynomial times
`quotientPoly`, exactly.

## Contents

* `lookupArgDeg`, `lookupGroupFits`, `Circuit.quotientFitsOk`: a runnable
  check on a circuit that bounds the degree of its folded constraints by
  `(quotientDegree + 1) * n - 1`. It computes, by the sweep `sweepDeg` over the
  natural numbers, a bound on the polynomial degree of every node, where the
  columns and the first-row and last-row selectors have degree `n - 1` and the
  transition selector has degree one. Each zero must be below
  `(quotientDegree + 1) * n`, and so must the two kinds of products in the
  constraint of each group of lookups: all messages times a difference of the
  lookup trace, and all messages but one times a multiplicity.
* `natDegree_compPoly_le_of_quotientFitsOk`: the degree bound the check gives.
* `honestQuotient`, `chunkCoordCols`, `honestQuotientCols`: the quotient, and
  the columns of its chunks in coordinates.
* `natDegree_honestQuotientCols_lt`, `coeff_honestQuotientCols`: each column
  has degree below `n`, and each of its coefficients is zero or a coordinate.
* `compPoly_eq_vanishing_mul_honestQuotient`: the folded constraints are the
  vanishing polynomial times the reassembled quotient.

## The degree counted by the check

The check counts the transition selector `X - g⁻¹` as a polynomial of degree
one, which is its degree. The recorded `maxConstraintDegree` of a circuit
counts it as degree zero. The two agree on zeros with at most one factor of the
transition selector and at most `quotientDegree + 1` factors of degree `n - 1`:
such a zero has degree at most `(quotientDegree + 1) * (n - 1) + 1`, below
`(quotientDegree + 1) * n`. A zero with two factors of the transition selector
can fail the check: `isTransition * isTransition * x * y` on two columns `x`,
`y`, with `maxConstraintDegree = 2`, has `quotientDegree = 1` and the bound
`1 + 1 + (n - 1) + (n - 1) = 2 * n`, which is not below `2 * n`.

## Assumptions

`g` is a primitive `2 ^ k`-th root of unity; the fixed, main and lookup columns
have degree below `2 ^ k`; the constraint values vanish at every point of the
domain. The constants `ι`, the structure constants `E.table`, the public values
and the scaled difference enter the constraints as constant polynomials.
-/

namespace CertiFri.Stark.Model

open Polynomial

variable {F : Type}

/-! ## The degree check -/

/-- A bound on the degree of the message of a lookup: the largest bound of its
arguments, given the bounds `degs` of the nodes. -/
def lookupArgDeg (degs : Array ℕ) (l : Lookup) : ℕ :=
  l.args.foldl (fun acc a => max acc (degs.getD a 0)) 0

/-- The degree check of one group of lookups, for a trace domain of order `n`:
with `s` the sum of the bounds of the messages of the group, the product of all
messages and a difference of the lookup trace (degree `n - 1`) has degree below
`cap`, and so has, for each lookup, the product of the other messages and its
multiplicity. -/
def lookupGroupFits (degs : Array ℕ) (n cap : ℕ) (group : Array Lookup) : Bool :=
  let s := ((List.range group.size).map fun j => lookupArgDeg degs (group.getD j default)).sum
  decide (s + (n - 1) < cap) &&
    (List.range group.size).all fun j =>
      decide (degs.getD (group.getD j default).multiplicity 0
        + (s - lookupArgDeg degs (group.getD j default)) < cap)

/-- **The degree check of a circuit** for a trace domain of order `n = 2 ^ k`.
It bounds the degree of each folded constraint, as a polynomial, by
`(quotientDegree + 1) * n - 1`, so that the quotient by the vanishing
polynomial has degree below `quotientDegree * n` and fits in `quotientDegree`
chunks of degree below `n`. The bounds of the nodes are those of `sweepDeg`,
with the columns and the first-row and last-row selectors of degree `n - 1`
and the transition selector of degree one. The groups of lookups are those of
`logupValues`. -/
def _root_.CertiFri.Stark.Circuit.quotientFitsOk (c : Circuit F) (k : ℕ) : Bool :=
  let n := 2 ^ k
  let degs := sweepDeg (n - 1) (n - 1) c.graph.nodes
  let cap := (c.quotientDegree + 1) * n
  let size := max c.lookupGroupSize 1
  c.graph.zeros.all (fun z => decide (degs.getD z 0 < cap)) &&
    (List.range (lookupGroups c.graph.lookups.size c.lookupGroupSize)).all fun g =>
      lookupGroupFits degs n cap (c.graph.lookups.extract (g * size) ((g + 1) * size))

/-- The zero `isTransition * isTransition * x * y` on two main columns, with
`maxConstraintDegree = 2`, fails the check on a domain of order `4`: its degree
bound `2 * 4` is not below `(quotientDegree + 1) * 4 = 8`. -/
example : (⟨⟨#[.isTransition, .var ⟨.main, false, 0⟩,
      .var ⟨.main, false, 1⟩, .mul 0 0, .mul 3 1, .mul 4 2], #[5], #[]⟩,
    2, 0, 0, 0, 1, 1, 2⟩ :
      Circuit ℕ).quotientFitsOk 2 = false := by
  decide +kernel

/-- The zero `isTransition * x * y` on two main columns, with
`maxConstraintDegree = 2`, passes the check on a domain of order `4`. -/
example : (⟨⟨#[.isTransition, .var ⟨.main, false, 0⟩,
      .var ⟨.main, false, 1⟩, .mul 0 1, .mul 3 2], #[4], #[]⟩,
    2, 0, 0, 0, 1, 1, 2⟩ :
      Circuit ℕ).quotientFitsOk 2 = true := by
  decide +kernel

/-- A sum over a list range is a sum over a range. -/
private theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The check of a group, unfolded. -/
private theorem lookupGroupFits_spec {degs : Array ℕ} {n cap : ℕ} {group : Array Lookup}
    (h : lookupGroupFits degs n cap group = true) :
    ∑ j ∈ Finset.range group.size, lookupArgDeg degs (group.getD j default) + (n - 1) < cap ∧
      ∀ j < group.size, degs.getD (group.getD j default).multiplicity 0 +
        (∑ i ∈ Finset.range group.size, lookupArgDeg degs (group.getD i default)
          - lookupArgDeg degs (group.getD j default)) < cap := by
  simp only [lookupGroupFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, sum_map_range] at h
  exact h

/-- A left fold of `max` is at least its start and every value it takes. -/
private theorem le_foldl_max (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun a ha => absurd ha List.not_mem_nil⟩
  | cons b l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f b))
    refine ⟨(le_max_left _ _).trans h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (le_max_right _ _).trans h1
    · exact h2 a ha

/-- The bound of every argument of a lookup is at most the bound of its
message. -/
private theorem le_lookupArgDeg (degs : Array ℕ) (l : Lookup) {a : ℕ} (ha : a ∈ l.args) :
    degs.getD a 0 ≤ lookupArgDeg degs l := by
  rw [lookupArgDeg, ← Array.foldl_toList]
  exact (le_foldl_max (fun a => degs.getD a 0) _ 0).2 a (Array.mem_toList_iff.mpr ha)

/-! ## The degree of the lookup constraints, group by group -/

section LookupDegree

variable {R : Type} [CommRing R]

private theorem ndeg_getD_ofFn_le {n : ℕ} (f : Fin n → R[X]) (D : ℕ)
    (hf : ∀ k, (f k).natDegree ≤ D) (i : ℕ) : ((Array.ofFn f).getD i 0).natDegree ≤ D := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · simpa using hf _
  · simp

private theorem ndeg_sumRange_le (n : ℕ) (f : ℕ → R[X]) (D : ℕ)
    (hf : ∀ i, (f i).natDegree ≤ D) : (sumRange n f).natDegree ≤ D := by
  rw [sumRange_eq]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => hf i

private theorem ndeg_coordMul_le (d : ℕ) (table a b : Array R[X]) (da db : ℕ)
    (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (ha : ∀ i, (a.getD i 0).natDegree ≤ da) (hb : ∀ i, (b.getD i 0).natDegree ≤ db) (i : ℕ) :
    ((coordMul d table a b).getD i 0).natDegree ≤ da + db := by
  unfold coordMul
  refine ndeg_getD_ofFn_le _ _ (fun k => ?_) i
  refine ndeg_sumRange_le _ _ _ fun i => ndeg_sumRange_le _ _ _ fun j => ?_
  refine (natDegree_mul_le ..).trans ?_
  rw [htable, add_zero]
  exact (natDegree_mul_le ..).trans (add_le_add (ha i) (hb j))

private theorem ndeg_coordOne_le (d D i : ℕ) :
    ((coordOne d : Array R[X]).getD i 0).natDegree ≤ D := by
  unfold coordOne
  refine ndeg_getD_ofFn_le _ _ (fun k => ?_) i
  split <;> simp

private theorem ndeg_getD_extract (a : Array R[X]) (start stop : ℕ)
    (ha : ∀ i, (a.getD i 0).natDegree = 0) (i : ℕ) :
    ((a.extract start stop).getD i 0).natDegree = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rw [← Array.getD_eq_getD_getElem?]
    exact ha _
  · simp

/-- A message has degree at most `E` when its arguments do and the challenges
are constants. -/
private theorem ndeg_lookupMessage_le (d : ℕ) (table beta gamma buf : Array R[X])
    (lookup : Lookup) (E : ℕ) (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hbeta : ∀ i, (beta.getD i 0).natDegree = 0) (hgamma : ∀ i, (gamma.getD i 0).natDegree = 0)
    (hbuf : ∀ a ∈ lookup.args, (buf.getD a 0).natDegree ≤ E) (i : ℕ) :
    ((lookupMessage d table beta gamma buf lookup).getD i 0).natDegree ≤ E := by
  simp only [lookupMessage]
  refine ndeg_getD_ofFn_le _ _ (fun k => ?_) i
  refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [hbeta]; exact Nat.zero_le _))
  generalize k.val = k
  rw [← Array.foldr_toList]
  have hl : ∀ a ∈ lookup.args.toList, (buf.getD a 0).natDegree ≤ E :=
    fun a ha => hbuf a (Array.mem_toList_iff.mp ha)
  generalize lookup.args.toList = l at hl ⊢
  induction l generalizing k with
  | nil => exact ndeg_getD_ofFn_le _ _ (fun _ => by simp) k
  | cons arg l ih =>
    rw [List.foldr_cons]
    have hl' : ∀ a ∈ l, (buf.getD a 0).natDegree ≤ E :=
      fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have hshift := fun k => ndeg_coordMul_le d table _ gamma E 0 htable
      (fun k' => ih k' hl') (fun j => (hgamma j).le) k
    refine ndeg_getD_ofFn_le _ _ (fun k => ?_) k
    split
    · exact (natDegree_add_le _ _).trans (max_le (hshift 0) (hl arg List.mem_cons_self))
    · exact hshift k

/-- The product of a list of tuples, the tuple at position `i` of degree at
most `mb (o + i)`. -/
private theorem ndeg_foldl_all_le (d : ℕ) (table : Array R[X])
    (htable : ∀ i, (table.getD i 0).natDegree = 0) (mb : ℕ → ℕ) (l : List (Array R[X]))
    (o : ℕ) (hl : ∀ i t, ((l.getD i #[]).getD t 0).natDegree ≤ mb (o + i))
    (acc : Array R[X]) (b : ℕ) (hacc : ∀ t, (acc.getD t 0).natDegree ≤ b) (t : ℕ) :
    ((l.foldl (coordMul d table) acc).getD t 0).natDegree ≤
      b + ∑ i ∈ Finset.range l.length, mb (o + i) := by
  induction l generalizing o acc b with
  | nil => simpa using hacc t
  | cons m l ih =>
    rw [List.foldl_cons, List.length_cons, Finset.sum_range_succ']
    have hl' : ∀ i t, ((l.getD i #[]).getD t 0).natDegree ≤ mb (o + 1 + i) := by
      intro i t
      have h := hl (i + 1) t
      rw [List.getD_cons_succ, show o + (i + 1) = o + 1 + i by omega] at h
      exact h
    have hm : ∀ t, (m.getD t 0).natDegree ≤ mb o := by
      intro t
      have h := hl 0 t
      rw [List.getD_cons_zero, Nat.add_zero] at h
      exact h
    refine (ih (o + 1) hl' _ _ (ndeg_coordMul_le d table acc m b (mb o) htable hacc hm)).trans
      (le_of_eq ?_)
    have hs : ∀ i ∈ Finset.range l.length, mb (o + 1 + i) = mb (o + (i + 1)) :=
      fun i _ => by rw [show o + 1 + i = o + (i + 1) by omega]
    rw [Finset.sum_congr rfl hs, Nat.add_zero]
    omega

/-- The product of the messages other than message `j`, over a list of
indices. -/
private theorem ndeg_foldl_others_le (d : ℕ) (table : Array R[X])
    (htable : ∀ i, (table.getD i 0).natDegree = 0) (messages : Array (Array R[X]))
    (mb : ℕ → ℕ) (hmsg : ∀ i t, ((messages.getD i #[]).getD t 0).natDegree ≤ mb i) (j : ℕ)
    (l : List ℕ) (acc : Array R[X]) (b : ℕ) (hacc : ∀ t, (acc.getD t 0).natDegree ≤ b)
    (t : ℕ) :
    ((l.foldl (fun product i =>
        if i = j then product else coordMul d table product (messages.getD i #[]))
      acc).getD t 0).natDegree ≤ b + (l.map fun i => if i = j then 0 else mb i).sum := by
  induction l generalizing acc b with
  | nil => simpa using hacc t
  | cons i l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    refine ih _ _ fun t => ?_
    split
    · next h => simpa [h] using hacc t
    · next h => simpa [h] using ndeg_coordMul_le d table acc _ b (mb i) htable hacc (hmsg i) t

/-- Leaving out one term of a sum over a range. -/
private theorem sum_ite_add (mb : ℕ → ℕ) {n j : ℕ} (hj : j < n) :
    ∑ i ∈ Finset.range n, (if i = j then 0 else mb i) + mb j = ∑ i ∈ Finset.range n, mb i := by
  have h2 : mb j = ∑ i ∈ Finset.range n, if i = j then mb i else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

/-- A left fold that keeps a degree bound on the entries. -/
private theorem ndeg_foldl_le {α : Type} (B : ℕ) (Q : α → Prop)
    (f : Array R[X] → α → Array R[X])
    (hf : ∀ b a, Q a → (∀ t, (b.getD t 0).natDegree ≤ B) → ∀ t, ((f b a).getD t 0).natDegree ≤ B)
    (l : List α) (hl : ∀ a ∈ l, Q a) (b : Array R[X])
    (hb : ∀ t, (b.getD t 0).natDegree ≤ B) (t : ℕ) :
    ((l.foldl f b).getD t 0).natDegree ≤ B := by
  induction l generalizing b with
  | nil => exact hb t
  | cons a l ih =>
    rw [List.foldl_cons]
    exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _
      (hf b a (hl a List.mem_cons_self) hb)

/-- The constraint of a group, message `i` of degree at most `mb i` and
multiplicity `j` of degree at most `mm j`. With `s = ∑ i, mb i`, the product of
all messages and the difference has degree at most `s + ddiff`, and the product
of the messages but message `j` and multiplicity `j` has degree at most
`mm j + (s - mb j)`. -/
private theorem ndeg_groupConstraint_le (d : ℕ) (table : Array R[X])
    (messages : Array (Array R[X])) (multiplicities diff : Array R[X]) (mb mm : ℕ → ℕ)
    (ddiff B : ℕ) (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hmsg : ∀ i t, ((messages.getD i #[]).getD t 0).natDegree ≤ mb i)
    (hmult : ∀ j, (multiplicities.getD j 0).natDegree ≤ mm j)
    (hdiff : ∀ t, (diff.getD t 0).natDegree ≤ ddiff)
    (hall : ∑ i ∈ Finset.range messages.size, mb i + ddiff ≤ B)
    (hone : ∀ j < messages.size, mm j + (∑ i ∈ Finset.range messages.size, mb i - mb j) ≤ B)
    (t : ℕ) :
    ((groupConstraint d table messages multiplicities diff).getD t 0).natDegree ≤ B := by
  simp only [groupConstraint]
  refine ndeg_foldl_le B (fun j => j < messages.size) _ ?_ _ (fun j hj => List.mem_range.mp hj)
    _ ?_ t
  · intro b j hj hb t
    refine ndeg_getD_ofFn_le _ _ (fun k => ?_) t
    refine (natDegree_sub_le _ _).trans (max_le (hb _) ((natDegree_mul_le ..).trans ?_))
    have hothers := ndeg_foldl_others_le d table htable messages mb hmsg j
      (List.range messages.size) (coordOne d) 0 (ndeg_coordOne_le d 0) k.val
    rw [sum_map_range] at hothers
    have hsum := sum_ite_add mb hj
    have hj' := hone j hj
    have hm := hmult j
    omega
  · intro t
    refine (ndeg_coordMul_le d table _ diff _ ddiff htable (fun t => ?_) hdiff t).trans hall
    rw [← Array.foldl_toList]
    have h := ndeg_foldl_all_le d table htable mb messages.toList 0 (fun i t => by
        rw [Nat.zero_add, List.getD_eq_getElem?_getD, Array.getElem?_toList,
          ← Array.getD_eq_getD_getElem?]
        exact hmsg i t)
      (coordOne d) 0 (ndeg_coordOne_le d 0) t
    simpa using h

/-- The lookup constraints, bounded group by group with the check. -/
private theorem ndeg_logupValues_le (d : ℕ) (hd : 0 < d) (table : Array R[X])
    (lookups : Array Lookup) (buf stage2 stage2Next publics deltaScaled : Array R[X])
    (isLastRow : R[X]) (groupSize : ℕ) (degs : Array ℕ) (n cap : ℕ)
    (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hpublics : ∀ i, (publics.getD i 0).natDegree = 0)
    (hdelta : ∀ i, (deltaScaled.getD i 0).natDegree = 0)
    (hbuf : ∀ i, (buf.getD i 0).natDegree ≤ degs.getD i 0)
    (hstage2 : ∀ i, (stage2.getD i 0).natDegree ≤ n - 1)
    (hstage2Next : ∀ i, (stage2Next.getD i 0).natDegree ≤ n - 1)
    (hlast : isLastRow.natDegree ≤ n - 1)
    (hfit : ∀ g < lookupGroups lookups.size groupSize,
      lookupGroupFits degs n cap
        (lookups.extract (g * max groupSize 1) ((g + 1) * max groupSize 1)) = true)
    (i : ℕ) :
    ((logupValues d table lookups buf stage2 stage2Next publics deltaScaled isLastRow
      groupSize).getD i 0).natDegree ≤ cap - 1 := by
  by_cases hi : i < lookupGroups lookups.size groupSize * d
  · have hg : i / d < lookupGroups lookups.size groupSize := by
      rw [Nat.div_lt_iff_lt_mul hd]
      exact hi
    have hk : i % d < d := Nat.mod_lt _ hd
    have hi' : i = i / d * d + i % d := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod i d).symm
    rw [hi', getD_logupValues d table lookups buf stage2 stage2Next publics deltaScaled isLastRow
      groupSize hg hk]
    generalize i / d = g at hg ⊢
    obtain ⟨hall, hone⟩ := lookupGroupFits_spec (hfit g hg)
    generalize lookups.extract (g * max groupSize 1) ((g + 1) * max groupSize 1) = chunk
      at hall hone ⊢
    refine ndeg_groupConstraint_le d table _ _ _
      (fun j => lookupArgDeg degs (chunk.getD j default))
      (fun j => degs.getD (chunk.getD j default).multiplicity 0) (n - 1) (cap - 1) htable
      ?_ ?_ ?_ ?_ ?_ _
    · intro j t
      by_cases hj : j < chunk.size
      · have e1 : (chunk.map (lookupMessage d table (publics.extract 0 d)
            (publics.extract d (2 * d)) buf)).getD j #[] =
            lookupMessage d table (publics.extract 0 d) (publics.extract d (2 * d)) buf
              chunk[j] := by
          simp [Array.getD, hj]
        have e2 : chunk.getD j default = chunk[j] := by simp [Array.getD, hj]
        rw [e1, e2]
        exact ndeg_lookupMessage_le d table _ _ buf _ _ htable
          (ndeg_getD_extract publics 0 d hpublics) (ndeg_getD_extract publics d (2 * d) hpublics)
          (fun a ha => (hbuf a).trans (le_lookupArgDeg degs _ ha)) t
      · have e1 : (chunk.map (lookupMessage d table (publics.extract 0 d)
            (publics.extract d (2 * d)) buf)).getD j #[] = #[] := by
          simp [Array.getD, hj]
        rw [e1]
        simp
    · intro j
      by_cases hj : j < chunk.size
      · have e1 : (chunk.map fun lookup => buf.getD lookup.multiplicity 0).getD j 0 =
            buf.getD chunk[j].multiplicity 0 := by
          simp [Array.getD, hj]
        have e2 : chunk.getD j default = chunk[j] := by simp [Array.getD, hj]
        rw [e1, e2]
        exact hbuf _
      · have e1 : (chunk.map fun lookup => buf.getD lookup.multiplicity 0).getD j 0 = 0 := by
          simp [Array.getD, hj]
        rw [e1]
        simp
    · intro j
      refine ndeg_getD_ofFn_le _ _ (fun k => ?_) j
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hstage2 _))
      split
      · exact hstage2 _
      · refine ndeg_getD_ofFn_le _ _ (fun k => ?_) k.val
        refine (natDegree_add_le _ _).trans (max_le (hstage2Next _) ?_)
        refine (natDegree_mul_le ..).trans ?_
        rw [hdelta, add_zero]
        exact hlast
    · rw [Array.size_map]
      omega
    · intro j hj
      rw [Array.size_map] at hj ⊢
      have := hone j hj
      omega
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [size_logupValues]; omega)]
    simp

end LookupDegree

/-! ## The degree of the folded constraints -/

section Field

variable {K : Type} [Field K]

private theorem ndeg_getD_map_C (a : Array K) (i : ℕ) :
    ((a.map C).getD i 0).natDegree = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? with
  | none => exact natDegree_zero
  | some x => exact natDegree_C x

private theorem ndeg_comp_C_mul_X_le (g : K) {p : K[X]} {D : ℕ} (hp : p.natDegree ≤ D) :
    (p.comp (C g * X)).natDegree ≤ D :=
  natDegree_comp_le.trans
    ((Nat.mul_le_mul hp ((natDegree_C_mul_le g X).trans natDegree_X_le)).trans
      (Nat.mul_one D).le)

/-- The row of polynomials of columns of degree below `n`. -/
private theorem rowDegLE_polyRow_lt (c : Circuit F) (n : ℕ) (g : K) (cols : Columns K)
    (hpre : ∀ j, (cols.pre j).natDegree < n) (hmain : ∀ j, (cols.main j).natDegree < n)
    (hstage2 : ∀ j, (cols.stage2 j).natDegree < n) (publics : Array K) :
    RowDegLE (polyRow c n g cols publics) (n - 1) (n - 1) where
  preprocessed := ndeg_getD_ofFn_le _ _ fun j => Nat.le_sub_one_of_lt (hpre j.val)
  preprocessedNext :=
    ndeg_getD_ofFn_le _ _ fun j => ndeg_comp_C_mul_X_le g (Nat.le_sub_one_of_lt (hpre j.val))
  main := ndeg_getD_ofFn_le _ _ fun j => Nat.le_sub_one_of_lt (hmain j.val)
  mainNext :=
    ndeg_getD_ofFn_le _ _ fun j => ndeg_comp_C_mul_X_le g (Nat.le_sub_one_of_lt (hmain j.val))
  stage2 := ndeg_getD_ofFn_le _ _ fun j => Nat.le_sub_one_of_lt (hstage2 j.val)
  stage2Next :=
    ndeg_getD_ofFn_le _ _ fun j => ndeg_comp_C_mul_X_le g (Nat.le_sub_one_of_lt (hstage2 j.val))
  publics := ndeg_getD_map_C publics
  isFirstRow :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_X_pow_le i).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  isLastRow := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    refine natDegree_pow_le.trans ((Nat.mul_le_mul_left i
      ((natDegree_C_mul_le g X).trans natDegree_X_le)).trans ?_)
    rw [Nat.mul_one]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  isTransition := natDegree_X_sub_C_le g⁻¹

/-- The check, unfolded. -/
private theorem quotientFitsOk_spec {c : Circuit F} {k : ℕ} (h : c.quotientFitsOk k = true) :
    (∀ i (hi : i < c.graph.zeros.size),
      (sweepDeg (2 ^ k - 1) (2 ^ k - 1) c.graph.nodes).getD c.graph.zeros[i] 0 <
        (c.quotientDegree + 1) * 2 ^ k) ∧
    ∀ g < lookupGroups c.graph.lookups.size c.lookupGroupSize,
      lookupGroupFits (sweepDeg (2 ^ k - 1) (2 ^ k - 1) c.graph.nodes) (2 ^ k)
        ((c.quotientDegree + 1) * 2 ^ k)
        (c.graph.lookups.extract (g * max c.lookupGroupSize 1)
          ((g + 1) * max c.lookupGroupSize 1)) = true := by
  simp only [Circuit.quotientFitsOk, Bool.and_eq_true, Array.all_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  exact h

/-- Every constraint value on the row of polynomials has degree at most
`(quotientDegree + 1) * 2 ^ k - 1` when the check passes. -/
private theorem ndeg_constraintVals_le (ι : F → K) (E : ExtData K) (c : Circuit F) {k : ℕ}
    (g : K) (cols : Columns K) (hpre : ∀ j, (cols.pre j).natDegree < 2 ^ k)
    (hmain : ∀ j, (cols.main j).natDegree < 2 ^ k)
    (hstage2 : ∀ j, (cols.stage2 j).natDegree < 2 ^ k) (publics deltaScaled : Array K)
    (hfit : c.quotientFitsOk k = true) (i : ℕ) :
    ((constraintVals (fun a => C (ι a)) E.d (E.table.map C) c (polyRow c (2 ^ k) g cols publics)
        (deltaScaled.map C)).getD i 0).natDegree ≤ (c.quotientDegree + 1) * 2 ^ k - 1 := by
  obtain ⟨hz, hl⟩ := quotientFitsOk_spec hfit
  have hrow := rowDegLE_polyRow_lt c (2 ^ k) g cols hpre hmain hstage2 publics
  have hbuf := natDegree_sweep_le (fun a => C (ι a)) (fun a => natDegree_C (ι a))
    c.graph.nodes hrow
  by_cases hi : i < c.graph.zeros.size
  · rw [getD_constraintVals_zero _ _ _ _ _ _ hi]
    have e : c.graph.zeros.getD i 0 = c.graph.zeros[i] := by simp [Array.getD, hi]
    rw [e]
    exact (hbuf _).trans (Nat.le_sub_one_of_lt (hz i hi))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [getD_constraintVals_logup]
    exact ndeg_logupValues_le E.d E.d_pos _ _ _ _ _ _ _ _ _ _ (2 ^ k) _
      (ndeg_getD_map_C E.table) hrow.publics (ndeg_getD_map_C deltaScaled) hbuf hrow.stage2
      hrow.stage2Next hrow.isLastRow hl j

/-- **The degree the check gives.** If the check passes, the folded
constraints have degree at most `(quotientDegree + 1) * 2 ^ k - 1`. -/
theorem natDegree_compPoly_le_of_quotientFitsOk (ι : F → K) (E : ExtData K) (c : Circuit F)
    {k : ℕ} (g : K) (cols : Columns K) (hpre : ∀ j, (cols.pre j).natDegree < 2 ^ k)
    (hmain : ∀ j, (cols.main j).natDegree < 2 ^ k)
    (hstage2 : ∀ j, (cols.stage2 j).natDegree < 2 ^ k) (publics deltaScaled : Array K) (α : K)
    (hfit : c.quotientFitsOk k = true) :
    (compPoly ι E.d E.table c (2 ^ k) g cols publics deltaScaled α).natDegree ≤
      (c.quotientDegree + 1) * 2 ^ k - 1 := by
  rw [compPoly, foldAlpha_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [← C_pow, mul_comm]
  exact (natDegree_C_mul_le _ _).trans
    (ndeg_constraintVals_le ι E c g cols hpre hmain hstage2 publics deltaScaled hfit i)

/-! ## The quotient and its columns -/

/-- The vanishing polynomial of a domain of order `n > 0` is monic. -/
private theorem monic_vanishing {n : ℕ} (hn : n ≠ 0) : (X ^ n - 1 : K[X]).Monic := by
  simpa using monic_X_pow_sub_C (1 : K) hn

/-- The vanishing polynomial of a domain of order `n` has degree `n`. -/
private theorem natDegree_vanishing (n : ℕ) : (X ^ n - 1 : K[X]).natDegree = n := by
  simpa using natDegree_X_pow_sub_C (n := n) (r := (1 : K))

/-- A polynomial that vanishes on the `n` powers of a primitive `n`-th root of
unity is the vanishing polynomial times its quotient by it. -/
theorem vanishing_mul_divByMonic {p : K[X]} {n : ℕ} {g : K} (hg : IsPrimitiveRoot g n)
    (hn : 0 < n) (hp : ∀ r < n, p.eval (g ^ r) = 0) :
    (X ^ n - 1) * (p /ₘ (X ^ n - 1)) = p := by
  have hm := monic_vanishing (K := K) hn.ne'
  have hr : p %ₘ (X ^ n - 1) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun r : Fin n => g ^ (r : ℕ)) ?_ ?_ ?_
    · intro a b hab
      exact Fin.ext (hg.pow_inj a.isLt b.isLt hab)
    · intro r
      have h := congrArg (eval (g ^ (r : ℕ))) (modByMonic_add_div p (X ^ n - 1))
      have hr1 : (g ^ (r : ℕ)) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hg.pow_eq_one, one_pow]
      rw [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, hr1, sub_self, zero_mul,
        add_zero, hp r r.isLt] at h
      exact h
    · rw [Fintype.card_fin]
      have h := natDegree_modByMonic_lt p hm (fun h1 => by
        have := natDegree_vanishing (K := K) n
        rw [h1, natDegree_one] at this
        omega)
      rwa [natDegree_vanishing] at h
  have h := modByMonic_add_div p (X ^ n - 1)
  rwa [hr, zero_add] at h

/-- The quotient of the folded constraints by the vanishing polynomial of the
domain of order `n`. -/
noncomputable def honestQuotient (ι : F → K) (E : ExtData K) (c : Circuit F) (n : ℕ) (g : K)
    (cols : Columns K) (publics deltaScaled : Array K) (α : K) : K[X] :=
  compPoly ι E.d E.table c n g cols publics deltaScaled α /ₘ (X ^ n - 1)

/-- The columns of the chunks of `Q`, in coordinates: chunk `i` is the part of
`Q` with the coefficients `n * i, …, n * i + n - 1`, shifted down, and column
`i * d + j` has the coordinates `j` of the coefficients of chunk `i`. The
columns of chunks from `chunks` on are zero. -/
noncomputable def chunkCoordCols (E : ExtData K) (n chunks : ℕ) (Q : K[X]) : ℕ → K[X] :=
  fun m =>
    if m / E.d < chunks then
      ∑ t ∈ Finset.range n, C (E.coord (Q.coeff (n * (m / E.d) + t)) (m % E.d)) * X ^ t
    else 0

/-- The honest columns of the quotient: those of the chunks of `honestQuotient`
in coordinates, `quotientDegree` chunks of `n` coefficients. -/
noncomputable def honestQuotientCols (ι : F → K) (E : ExtData K) (c : Circuit F) (n : ℕ) (g : K)
    (cols : Columns K) (publics deltaScaled : Array K) (α : K) : ℕ → K[X] :=
  chunkCoordCols E n c.quotientDegree (honestQuotient ι E c n g cols publics deltaScaled α)

/-- A coefficient of `∑ t < n, C (a t) * X ^ t`. -/
private theorem coeff_sum_range_C_mul_X_pow (a : ℕ → K) (n t : ℕ) :
    (∑ s ∈ Finset.range n, C (a s) * X ^ s).coeff t = if t < n then a t else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

/-- Each column of the chunks has degree below `n`. -/
theorem natDegree_chunkCoordCols_lt (E : ExtData K) {n : ℕ} (hn : 0 < n) (chunks : ℕ) (Q : K[X])
    (m : ℕ) : (chunkCoordCols E n chunks Q m).natDegree < n := by
  rw [chunkCoordCols]
  split
  · refine Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun t ht => ?_)
      (Nat.sub_one_lt_of_lt hn)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp ht))
  · rw [natDegree_zero]
    exact hn

/-- Each coefficient of a column of the chunks is zero or a coordinate of an
element: coordinate `m % d` for column `m`. -/
theorem coeff_chunkCoordCols (E : ExtData K) (n chunks : ℕ) (Q : K[X]) (m t : ℕ) :
    (chunkCoordCols E n chunks Q m).coeff t = 0 ∨
      ∃ y, (chunkCoordCols E n chunks Q m).coeff t = E.coord y (m % E.d) := by
  rw [chunkCoordCols]
  split
  · rw [coeff_sum_range_C_mul_X_pow]
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl (coeff_zero t)

/-- Summing chunk by chunk is summing over the coefficients. -/
private theorem sum_range_mul_add {M : Type} [AddCommMonoid M] (f : ℕ → M) (n q : ℕ) :
    ∑ i ∈ Finset.range q, ∑ t ∈ Finset.range n, f (n * i + t) =
      ∑ m ∈ Finset.range (n * q), f m := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-- **The quotient, reassembled from its columns.** If `Q` has no coefficient
from `n * chunks` on, the quotient reassembled from the columns of its chunks
is `Q`. -/
theorem quotientPoly_chunkCoordCols (E : ExtData K) (n chunks : ℕ) (Q : K[X]) (cols : Columns K)
    (hQ : ∀ t, n * chunks ≤ t → Q.coeff t = 0) :
    quotientPoly E.basis E.d n chunks { cols with quotient := chunkCoordCols E n chunks Q } =
      Q := by
  have hd := E.d_pos
  have hchunk : ∀ i < chunks,
      ∑ j ∈ Finset.range E.d, C (E.basis j) * chunkCoordCols E n chunks Q (i * E.d + j) =
        ∑ t ∈ Finset.range n, C (Q.coeff (n * i + t)) * X ^ t := by
    intro i hi
    have hcol : ∀ j ∈ Finset.range E.d, chunkCoordCols E n chunks Q (i * E.d + j) =
        ∑ t ∈ Finset.range n, C (E.coord (Q.coeff (n * i + t)) j) * X ^ t := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 : (i * E.d + j) / E.d = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj', Nat.zero_add]
      have h2 : (i * E.d + j) % E.d = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
      rw [chunkCoordCols, h1, h2]
      simp only [hi, ↓reduceIte]
    rw [Finset.sum_congr rfl fun j hj => congrArg (C (E.basis j) * ·) (hcol j hj)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [← E.sum_coord (Q.coeff (n * i + t))]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul]
    ring
  show ∑ i ∈ Finset.range chunks, X ^ (n * i) *
      ∑ j ∈ Finset.range E.d, C (E.basis j) * chunkCoordCols E n chunks Q (i * E.d + j) = Q
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (X ^ (n * i) * ·) (hchunk i (Finset.mem_range.mp hi))]
  have hterm : ∀ i ∈ Finset.range chunks,
      X ^ (n * i) * ∑ t ∈ Finset.range n, C (Q.coeff (n * i + t)) * X ^ t =
        ∑ t ∈ Finset.range n, C (Q.coeff (n * i + t)) * X ^ (n * i + t) := by
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, sum_range_mul_add (fun m => C (Q.coeff m) * X ^ m) n chunks]
  ext t
  rw [coeff_sum_range_C_mul_X_pow]
  split
  · rfl
  · next h => exact (hQ t (Nat.le_of_not_lt h)).symm

/-- The folded constraints do not read the columns of the quotient. -/
theorem compPoly_with_quotient (ι : F → K) (d : ℕ) (T : Array K) (c : Circuit F) (n : ℕ) (g : K)
    (cols : Columns K) (q : ℕ → K[X]) (publics deltaScaled : Array K) (α : K) :
    compPoly ι d T c n g { cols with quotient := q } publics deltaScaled α =
      compPoly ι d T c n g cols publics deltaScaled α :=
  rfl

/-- Each honest column of the quotient has degree below `2 ^ k`. -/
theorem natDegree_honestQuotientCols_lt (ι : F → K) (E : ExtData K) (c : Circuit F) (k : ℕ)
    (g : K) (cols : Columns K) (publics deltaScaled : Array K) (α : K) (i : ℕ) :
    (honestQuotientCols ι E c (2 ^ k) g cols publics deltaScaled α i).natDegree < 2 ^ k :=
  natDegree_chunkCoordCols_lt E (Nat.two_pow_pos k) _ _ i

/-- Each coefficient of the honest column `i` of the quotient is zero or the
coordinate `i % d` of an element. -/
theorem coeff_honestQuotientCols (ι : F → K) (E : ExtData K) (c : Circuit F) (n : ℕ) (g : K)
    (cols : Columns K) (publics deltaScaled : Array K) (α : K) (i t : ℕ) :
    (honestQuotientCols ι E c n g cols publics deltaScaled α i).coeff t = 0 ∨
      ∃ y, (honestQuotientCols ι E c n g cols publics deltaScaled α i).coeff t =
        E.coord y (i % E.d) :=
  coeff_chunkCoordCols E n _ _ i t

/-- **The honest quotient.** Let `g` be a primitive `2 ^ k`-th root of unity,
the fixed, main and lookup columns have degree below `2 ^ k`, the constraint
values vanish on every row of the domain, and the degree check pass. Then the
folded constraints are the vanishing polynomial of the domain times the
quotient reassembled from the honest columns. -/
theorem compPoly_eq_vanishing_mul_honestQuotient (ι : F → K) (E : ExtData K) (c : Circuit F)
    {k : ℕ} {g : K} (hg : IsPrimitiveRoot g (2 ^ k)) (cols : Columns K)
    (hpre : ∀ j, (cols.pre j).natDegree < 2 ^ k) (hmain : ∀ j, (cols.main j).natDegree < 2 ^ k)
    (hstage2 : ∀ j, (cols.stage2 j).natDegree < 2 ^ k) (publics deltaScaled : Array K) (α : K)
    (hvan : ∀ r < 2 ^ k, ∀ i, (constraintVals ι E.d E.table c
      (pointRow c (2 ^ k) g cols publics (g ^ r)) deltaScaled).getD i 0 = 0)
    (hfit : c.quotientFitsOk k = true) :
    compPoly ι E.d E.table c (2 ^ k) g
        { cols with quotient := honestQuotientCols ι E c (2 ^ k) g cols publics deltaScaled α }
        publics deltaScaled α =
      (X ^ (2 ^ k) - 1) * quotientPoly E.basis E.d (2 ^ k) c.quotientDegree
        { cols with quotient := honestQuotientCols ι E c (2 ^ k) g cols publics deltaScaled α } := by
  have hn : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [compPoly_with_quotient]
  have heval : ∀ r < 2 ^ k,
      (compPoly ι E.d E.table c (2 ^ k) g cols publics deltaScaled α).eval (g ^ r) = 0 := by
    intro r hr
    rw [eval_compPoly, foldAlpha_eq_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [hvan r hr i, zero_mul]
  have hdiv := vanishing_mul_divByMonic hg hn heval
  have hdeg := natDegree_compPoly_le_of_quotientFitsOk ι E c g cols hpre hmain hstage2 publics
    deltaScaled α hfit
  have hQ : ∀ t, 2 ^ k * c.quotientDegree ≤ t →
      (honestQuotient ι E c (2 ^ k) g cols publics deltaScaled α).coeff t = 0 := by
    intro t ht
    by_cases h0 : honestQuotient ι E c (2 ^ k) g cols publics deltaScaled α = 0
    · rw [h0, coeff_zero]
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have hv : (X ^ (2 ^ k) - 1 : K[X]) ≠ 0 := (monic_vanishing hn.ne').ne_zero
      have hm := natDegree_mul hv h0
      rw [natDegree_vanishing, honestQuotient, hdiv] at hm
      rw [honestQuotient] at h0 ⊢
      rw [hm, add_mul, one_mul] at hdeg
      rw [Nat.mul_comm] at ht
      omega
  rw [honestQuotientCols, quotientPoly_chunkCoordCols E _ _ _ cols hQ, honestQuotient, hdiv]

end Field

end CertiFri.Stark.Model

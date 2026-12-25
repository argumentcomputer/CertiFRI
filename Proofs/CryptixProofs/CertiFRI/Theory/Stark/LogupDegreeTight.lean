import Mathlib
import CryptixProofs.CertiFRI.Theory.Stark.Logup

/-!
# The degree of the lookup constraints, group by group

`natDegree_logupValues_le` (`LogupDegree.lean`) bounds every lookup constraint by
`(max groupSize 1 + 1) * E` for one bound `E` on all inputs. Here the inputs have separate
bounds: the argument nodes of the lookups `Em`, the multiplicity nodes `Mm`, and the accumulator
difference `Dd` (the lookup trace, and its next row plus the selector times the boundary term).

A group of `k` messages has the constraint `(∏_j m_j) · diff - ∑_j c_j · ∏_{j' ≠ j} m_{j'}`: the
first product has degree at most `k · Em + Dd`, each subtracted one at most `k · Em + Mm`
(a product over all `k` indices, one of which is skipped). A group has at most
`min (max groupSize 1) lookups.size` messages, so every lookup constraint has degree at most

  `min (max groupSize 1) lookups.size · Em + max Dd Mm`

(`natDegree_logupValues_le_tight`).
-/

namespace Cryptix.CertiFRI.Stark.Model

open Polynomial

variable {R : Type} [CommRing R]

/-! ## Arrays -/

private theorem natDegree_getD_ofFn_le {n : ℕ} (f : Fin n → R[X]) (D : ℕ)
    (hf : ∀ k, (f k).natDegree ≤ D) (i : ℕ) : ((Array.ofFn f).getD i 0).natDegree ≤ D := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · simpa using hf _
  · simp

private theorem natDegree_getD_append_le (a b : Array R[X]) (D : ℕ)
    (ha : ∀ i, (a.getD i 0).natDegree ≤ D) (hb : ∀ i, (b.getD i 0).natDegree ≤ D) (i : ℕ) :
    ((a ++ b).getD i 0).natDegree ≤ D := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rw [← Array.getD_eq_getD_getElem?]
    exact ha i
  · rw [← Array.getD_eq_getD_getElem?]
    exact hb _

private theorem natDegree_getD_extract (a : Array R[X]) (start stop : ℕ)
    (ha : ∀ i, (a.getD i 0).natDegree = 0) (i : ℕ) :
    ((a.extract start stop).getD i 0).natDegree = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rw [← Array.getD_eq_getD_getElem?]
    exact ha _
  · simp

private theorem natDegree_getD_getD_le (messages : Array (Array R[X])) (E : ℕ)
    (hmsg : ∀ m ∈ messages, ∀ i, (m.getD i 0).natDegree ≤ E) (j i : ℕ) :
    ((messages.getD j #[]).getD i 0).natDegree ≤ E := by
  by_cases hj : j < messages.size
  · have h : messages.getD j #[] = messages[j] := by simp [Array.getD, hj]
    rw [h]
    exact hmsg _ (Array.getElem_mem hj) i
  · have h : messages.getD j #[] = #[] := by simp [Array.getD, hj]
    rw [h]
    simp

private theorem natDegree_foldl_append_le {α : Type} (f : α → Array R[X]) (D : ℕ)
    (hf : ∀ g i, ((f g).getD i 0).natDegree ≤ D) (l : List α) (out : Array R[X])
    (hout : ∀ i, (out.getD i 0).natDegree ≤ D) (i : ℕ) :
    ((l.foldl (fun out g => out ++ f g) out).getD i 0).natDegree ≤ D := by
  induction l generalizing out with
  | nil => exact hout i
  | cons g l ih =>
    rw [List.foldl_cons]
    exact ih _ (natDegree_getD_append_le _ _ D hout (hf g))

/-! ## Sums and products of tuples -/

private theorem natDegree_foldl_add_le (f : ℕ → R[X]) (D : ℕ) (hf : ∀ i, (f i).natDegree ≤ D)
    (l : List ℕ) (acc : R[X]) (hacc : acc.natDegree ≤ D) :
    (l.foldl (fun acc i => acc + f i) acc).natDegree ≤ D := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons i l ih =>
    rw [List.foldl_cons]
    exact ih _ ((natDegree_add_le _ _).trans (max_le hacc (hf i)))

private theorem natDegree_sumRange_le (n : ℕ) (f : ℕ → R[X]) (D : ℕ)
    (hf : ∀ i, (f i).natDegree ≤ D) : (sumRange n f).natDegree ≤ D :=
  natDegree_foldl_add_le f D hf _ 0 (by simp)

private theorem natDegree_coordMul_le (d : ℕ) (table a b : Array R[X]) (da db : ℕ)
    (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (ha : ∀ i, (a.getD i 0).natDegree ≤ da) (hb : ∀ i, (b.getD i 0).natDegree ≤ db) (i : ℕ) :
    ((coordMul d table a b).getD i 0).natDegree ≤ da + db := by
  unfold coordMul
  refine natDegree_getD_ofFn_le _ _ (fun k => ?_) i
  refine natDegree_sumRange_le _ _ _ fun i => natDegree_sumRange_le _ _ _ fun j => ?_
  refine (natDegree_mul_le ..).trans ?_
  rw [htable, add_zero]
  exact (natDegree_mul_le ..).trans (add_le_add (ha i) (hb j))

private theorem natDegree_coordOne_le (d D i : ℕ) :
    ((coordOne d : Array R[X]).getD i 0).natDegree ≤ D := by
  unfold coordOne
  refine natDegree_getD_ofFn_le _ _ (fun k => ?_) i
  split <;> simp

private theorem natDegree_foldl_coordMul_le (d : ℕ) (table : Array R[X]) (E : ℕ)
    (htable : ∀ i, (table.getD i 0).natDegree = 0) (l : List (Array R[X]))
    (hl : ∀ m ∈ l, ∀ i, (m.getD i 0).natDegree ≤ E) (acc : Array R[X]) (n : ℕ)
    (hacc : ∀ i, (acc.getD i 0).natDegree ≤ n) (i : ℕ) :
    ((l.foldl (coordMul d table) acc).getD i 0).natDegree ≤ n + l.length * E := by
  induction l generalizing acc n with
  | nil => simpa using hacc i
  | cons m l ih =>
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (fun m' hm' => hl m' (List.mem_cons_of_mem _ hm')) _ _
      (natDegree_coordMul_le d table acc m n E htable hacc (hl m List.mem_cons_self))

private theorem natDegree_foldl_others_le (d : ℕ) (table : Array R[X]) (E : ℕ)
    (htable : ∀ i, (table.getD i 0).natDegree = 0) (messages : Array (Array R[X]))
    (hmsg : ∀ m ∈ messages, ∀ i, (m.getD i 0).natDegree ≤ E) (j : ℕ) (l : List ℕ)
    (acc : Array R[X]) (n : ℕ) (hacc : ∀ i, (acc.getD i 0).natDegree ≤ n) (i : ℕ) :
    ((l.foldl (fun product i =>
        if i = j then product else coordMul d table product (messages.getD i #[]))
      acc).getD i 0).natDegree ≤ n + l.length * E := by
  induction l generalizing acc n with
  | nil => simpa using hacc i
  | cons m l ih =>
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm]
    refine ih _ _ fun i => ?_
    split
    · exact (hacc i).trans (Nat.le_add_right _ _)
    · exact natDegree_coordMul_le d table acc _ n E htable hacc
        (natDegree_getD_getD_le messages E hmsg m) i

/-! ## Messages and constraints -/

/-- A message has the degree of its argument nodes, when the challenges are constants. -/
theorem natDegree_lookupMessage_le_args (d : ℕ) (table beta gamma buf : Array R[X])
    (lookup : Lookup) (Em : ℕ) (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hbeta : ∀ i, (beta.getD i 0).natDegree = 0) (hgamma : ∀ i, (gamma.getD i 0).natDegree = 0)
    (hargs : ∀ a ∈ lookup.args, (buf.getD a 0).natDegree ≤ Em) (i : ℕ) :
    ((lookupMessage d table beta gamma buf lookup).getD i 0).natDegree ≤ Em := by
  simp only [lookupMessage]
  refine natDegree_getD_ofFn_le _ _ (fun k => ?_) i
  refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [hbeta]; exact Nat.zero_le _))
  generalize k.val = k
  rw [← Array.foldr_toList]
  have hl : ∀ a ∈ lookup.args.toList, (buf.getD a 0).natDegree ≤ Em :=
    fun a ha => hargs a (Array.mem_toList_iff.mp ha)
  generalize lookup.args.toList = L at hl ⊢
  induction L generalizing k with
  | nil => exact natDegree_getD_ofFn_le _ _ (fun _ => by simp) k
  | cons arg l ih =>
    rw [List.foldr_cons]
    have hshift := fun k => natDegree_coordMul_le d table _ gamma Em 0 htable
      (fun j => ih j (fun a ha => hl a (List.mem_cons_of_mem _ ha))) (fun j => (hgamma j).le) k
    refine natDegree_getD_ofFn_le _ _ (fun k => ?_) k
    split
    · exact (natDegree_add_le _ _).trans (max_le (hshift 0) (hl arg List.mem_cons_self))
    · exact hshift k

private theorem natDegree_foldl_sub_le_tight (d : ℕ) (table : Array R[X])
    (messages : Array (Array R[X])) (multiplicities : Array R[X]) (Em Mm B : ℕ)
    (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hmsg : ∀ m ∈ messages, ∀ i, (m.getD i 0).natDegree ≤ Em)
    (hmult : ∀ i, (multiplicities.getD i 0).natDegree ≤ Mm)
    (hB : messages.size * Em + Mm ≤ B) (l : List ℕ) (acc : Array R[X])
    (hacc : ∀ i, (acc.getD i 0).natDegree ≤ B) (i : ℕ) :
    ((l.foldl
      (fun acc j =>
        Array.ofFn (n := d) fun k =>
          acc.getD k.val 0 -
            ((List.range messages.size).foldl
              (fun product i =>
                if i = j then product else coordMul d table product (messages.getD i #[]))
              (coordOne d)).getD k.val 0 * multiplicities.getD j 0)
      acc).getD i 0).natDegree ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc i
  | cons j l ih =>
    rw [List.foldl_cons]
    refine ih _ fun i => natDegree_getD_ofFn_le _ _ (fun k => ?_) i
    refine (natDegree_sub_le _ _).trans (max_le (hacc _) ((natDegree_mul_le ..).trans ?_))
    refine le_trans (add_le_add ?_ (hmult j)) hB
    simpa using natDegree_foldl_others_le d table Em htable messages hmsg j
      (List.range messages.size) (coordOne d) 0 (natDegree_coordOne_le d 0) k.val

/-- The constraint of a group of `k` messages of degree at most `Em`, with multiplicities of
degree at most `Mm` and a difference of degree at most `Dd`, has degree at most
`k * Em + max Dd Mm`. -/
theorem natDegree_groupConstraint_le_tight (d : ℕ) (table : Array R[X])
    (messages : Array (Array R[X])) (multiplicities diff : Array R[X]) (Em Mm Dd : ℕ)
    (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hmsg : ∀ m ∈ messages, ∀ i, (m.getD i 0).natDegree ≤ Em)
    (hmult : ∀ i, (multiplicities.getD i 0).natDegree ≤ Mm)
    (hdiff : ∀ i, (diff.getD i 0).natDegree ≤ Dd) (i : ℕ) :
    ((groupConstraint d table messages multiplicities diff).getD i 0).natDegree ≤
      messages.size * Em + max Dd Mm := by
  simp only [groupConstraint]
  refine natDegree_foldl_sub_le_tight d table messages multiplicities Em Mm _ htable hmsg hmult
    (Nat.add_le_add_left (le_max_right _ _) _) _ _ (fun i => ?_) i
  refine (natDegree_coordMul_le d table _ diff _ Dd htable (fun i => ?_) hdiff i).trans
    (Nat.add_le_add_left (le_max_left _ _) _)
  rw [← Array.foldl_toList]
  simpa using natDegree_foldl_coordMul_le d table Em htable messages.toList
    (fun m hm => hmsg m (Array.mem_toList_iff.mp hm)) (coordOne d) 0
    (natDegree_coordOne_le d 0) i

/-- **The degree of the lookup constraints, group by group.** With constant structure constants
and public values, argument nodes of degree at most `Em`, multiplicity nodes of degree at most
`Mm`, a lookup trace and its next row of degree at most `Dd`, and a selector and boundary term
whose product has degree at most `Dd`, every lookup constraint has degree at most
`min (max groupSize 1) lookups.size * Em + max Dd Mm`. -/
theorem natDegree_logupValues_le_tight (d : ℕ) (table : Array R[X]) (lookups : Array Lookup)
    (buf stage2 stage2Next publics delta : Array R[X]) (sel : R[X])
    (groupSize Em Mm Dd ds dδ : ℕ) (htable : ∀ i, (table.getD i 0).natDegree = 0)
    (hpublics : ∀ i, (publics.getD i 0).natDegree = 0)
    (hargs : ∀ l ∈ lookups, ∀ a ∈ l.args, (buf.getD a 0).natDegree ≤ Em)
    (hmult : ∀ l ∈ lookups, (buf.getD l.multiplicity 0).natDegree ≤ Mm)
    (hstage2 : ∀ i, (stage2.getD i 0).natDegree ≤ Dd)
    (hstage2Next : ∀ i, (stage2Next.getD i 0).natDegree ≤ Dd)
    (hdelta : ∀ i, (delta.getD i 0).natDegree ≤ dδ) (hsel : sel.natDegree ≤ ds)
    (hsum : ds + dδ ≤ Dd) (i : ℕ) :
    ((logupValues d table lookups buf stage2 stage2Next publics delta sel
      groupSize).getD i 0).natDegree ≤
      min (max groupSize 1) lookups.size * Em + max Dd Mm := by
  simp only [logupValues]
  refine natDegree_foldl_append_le _ _ (fun g i => ?_) _ #[] (fun i => by simp) i
  have hmem : ∀ l ∈ lookups.extract (g * max groupSize 1) ((g + 1) * max groupSize 1),
      l ∈ lookups := fun l hl => by
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hl
    rw [Array.getElem_extract]
    exact Array.getElem_mem _
  have hsize : ((lookups.extract (g * max groupSize 1) ((g + 1) * max groupSize 1)).map
      (lookupMessage d table (publics.extract 0 d) (publics.extract d (2 * d)) buf)).size ≤
      min (max groupSize 1) lookups.size := by
    rw [Array.size_map, Array.size_extract, Nat.succ_mul]
    omega
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right Em hsize) _)
  refine natDegree_groupConstraint_le_tight d table _ _ _ Em Mm Dd htable ?_ (fun j => ?_)
    (fun j => ?_) i
  · intro m hm j
    obtain ⟨lookup, hl, rfl⟩ := Array.mem_map.mp hm
    exact natDegree_lookupMessage_le_args d table _ _ buf lookup Em htable
      (natDegree_getD_extract publics 0 d hpublics)
      (natDegree_getD_extract publics d (2 * d) hpublics) (hargs lookup (hmem lookup hl)) j
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases h : (lookups.extract (g * max groupSize 1) ((g + 1) * max groupSize 1))[j]? with
    | none => simp
    | some lookup =>
      simpa using hmult lookup (hmem lookup (Array.mem_of_getElem? h))
  · refine natDegree_getD_ofFn_le _ _ (fun k => ?_) j
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hstage2 _))
    split
    · exact hstage2 _
    · refine natDegree_getD_ofFn_le _ _ (fun k => ?_) k.val
      refine (natDegree_add_le _ _).trans (max_le (hstage2Next _) ?_)
      exact (natDegree_mul_le ..).trans ((Nat.add_le_add hsel (hdelta _)).trans hsum)

end Cryptix.CertiFRI.Stark.Model

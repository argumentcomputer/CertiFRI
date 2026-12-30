import CryptixProofs.CertiAkita.Transcript
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# An explicit tape for collecting the one-fold transcript

The slot order is root step, row, scalar point, Boolean vertex and
terminal step, with terminal step varying fastest. The existing
`List.Subtype.fintype` instances enumerate distinct points. Use the same
finite support even for small moduli where several list entries coincide.
-/

namespace Cryptix.CertiAkita.Quantum.Transcript

private def enumerate {α : Type} [DecidableEq α] (xs : List α) :
    Fin xs.dedup.length ≃ {x // x ∈ xs} :=
  (List.Nodup.getEquiv _ (List.nodup_dedup xs)).trans
    (Equiv.subtypeEquivRight fun _ => List.mem_dedup)

private theorem enum_card {α : Type} [DecidableEq α] (xs : List α) :
    Fintype.card {x // x ∈ xs} = xs.dedup.length :=
  (Fintype.card_congr (enumerate xs).symm).trans (Fintype.card_fin _)

private def product {A B : Type} {m n : ℕ} (e : Fin m ≃ A) (f : Fin n ≃ B) :
    Fin (m * n) ≃ A × B :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr e f)

variable {q : ℕ} [NeZero q] (p : Params q)

private theorem vertices_length (q : ℕ) [NeZero q] (n : ℕ) :
    (FusedTree.vertices q n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [FusedTree.vertices, ih, Nat.pow_succ, Nat.mul_two]

private theorem vertices_unique (h : (0 : Fin q) ≠ 1) (n : ℕ) :
    (FusedTree.vertices q n).Nodup := by
  induction n with
  | zero => simp [FusedTree.vertices]
  | succ n ih =>
    rw [FusedTree.vertices, List.nodup_append]
    refine ⟨ih.map (by intro a b e; exact (List.cons.inj e).2),
      ih.map (by intro a b e; exact (List.cons.inj e).2), ?_⟩
    intro a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact fun e => h (List.cons.inj e).1

theorem scalar_bound (q : ℕ) [NeZero q] : Fintype.card (Scalar q) ≤ 4 := by
  rw [enum_card (FoldRows.points q)]
  exact (List.dedup_sublist _).length_le

/-- In particular the two labels `-1` and `2` coincide modulo three. -/
theorem scalar_count (q : ℕ) [NeZero q] : Fintype.card (Scalar q) = min q 4 := by
  rw [enum_card (FoldRows.points q)]
  rcases le_or_gt q 3 with hq | hq
  · have h := NeZero.ne q
    have h1 : (FoldRows.points 1).dedup.length = 1 := by decide +kernel
    rcases show q = 1 ∨ q = 2 ∨ q = 3 by omega with rfl | rfl | rfl
    · exact h1
    · rfl
    · rfl
  · have one : (1 : Fin q).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < q by omega)]
    have two : (2 : Fin q).val = 2 := by
      change 2 % q = 2
      exact Nat.mod_eq_of_lt (by omega)
    have neg : (-(1 : Fin q)).val = q - 1 := by
      have hn : (1 : Fin q) ≠ 0 := Fin.ne_of_val_ne (by rw [one, Fin.val_zero]; decide)
      rw [Fin.val_neg, ite_eq_right hn, one]
    have nd : (FoldRows.points q).Nodup := by
      simp only [FoldRows.points, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        Fin.ext_iff, Fin.val_zero, one, two, neg, or_false, not_false_eq_true, and_true]
      omega
    rw [List.dedup_eq_self.mpr nd, Nat.min_eq_right hq]
    rfl

theorem vertex_bound : Fintype.card (Vertex p) ≤ 2^(p.tail + 2) := by
  rw [enum_card (FusedTree.vertices q (p.tail+2)), ← vertices_length q]
  exact (List.dedup_sublist _).length_le

theorem vertex_count_of_one_lt (hq : 1 < q) : Fintype.card (Vertex p) = 2^(p.tail + 2) := by
  have hne : (0 : Fin q) ≠ 1 := Fin.ne_of_val_ne (by
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hq]
    decide)
  rw [enum_card (FusedTree.vertices q (p.tail+2)),
    List.dedup_eq_self.mpr (vertices_unique hne _), vertices_length]

theorem vertex_count (hq : 2 < q) : Fintype.card (Vertex p) = 2^(p.tail + 2) :=
  vertex_count_of_one_lt p (by omega)

theorem vertex_count_exact : Fintype.card (Vertex p) = (min q 2)^(p.tail+2) := by
  by_cases h : 1 < q
  · rw [vertex_count_of_one_lt p h, Nat.min_eq_right h]
  have hq : q = 1 := by have := NeZero.ne q; omega
  subst q
  rw [Nat.min_eq_left (by decide : 1 ≤ 2), one_pow]
  refine Fintype.card_eq_one_iff.mpr ⟨first p, fun v => Subtype.ext ?_⟩
  apply List.ext_getElem
  · exact (FusedTree.vertex_length v.property).trans
      (FusedTree.vertex_length (first p).property).symm
  · intros; exact Subsingleton.elim _ _

/-- Every leaf has the same terminal depth, since its first two
coordinates are consumed by packing and position. -/
private def leafEquiv : (Σ v : Vertex p, Steps p v) ≃ Vertex p × Fin (2^p.tail + 1) :=
  Equiv.sigmaEquivProdOfEquiv fun v =>
    finCongr (congrArg (fun n => 2^n + 1) (point p v).2)

theorem slot_card :
    Fintype.card (Slot p) = (p.count+1)*9*Fintype.card (Scalar q)*
      Fintype.card (Vertex p)*(2^p.tail+1) := by
  simp only [Slot, Fintype.card_prod, Fintype.card_congr (leafEquiv p), Fintype.card_fin,
    Nat.mul_assoc]

theorem slot_count (hq : 2 < q) :
    Fintype.card (Slot p) = (p.count+1)*9*Fintype.card (Scalar q)*
      2^(p.tail+2)*(2^p.tail+1) := by
  rw [slot_card, vertex_count p hq]

theorem slot_count_exact :
    Fintype.card (Slot p) = (p.count+1)*9*(min q 4)*(min q 2)^(p.tail+2)*(2^p.tail+1) := by
  rw [slot_card, scalar_count, vertex_count_exact]

theorem slot_bound :
    Fintype.card (Slot p) ≤ (p.count+1)*9*4*2^(p.tail+2)*(2^p.tail+1) := by
  rw [slot_card]
  gcongr
  · exact scalar_bound _
  · exact vertex_bound _

theorem slot_pos : 0 < Fintype.card (Slot p) :=
  Fintype.card_pos_iff.mpr ⟨(0, 0, zeroScalar q, ⟨first p, 0⟩)⟩

/-- Number of measurements before the final answer readout. -/
def N : ℕ := Fintype.card (Slot p) - 1

theorem count_eq : N p + 1 = Fintype.card (Slot p) := Nat.sub_add_cancel (slot_pos p)

/-- A permutation of all slots into tape order. Both directions use
mixed-radix indexing and the list order of the verifier. -/
def schedule : Fin (N p + 1) ≃ Slot p :=
  let e := product (Equiv.refl (Fin (p.count+1))) (product (Equiv.refl (Fin 9))
    (product (enumerate (FoldRows.points q))
      ((product (enumerate (FusedTree.vertices q (p.tail+2)))
        (Equiv.refl (Fin (2^p.tail+1)))).trans (leafEquiv p).symm)))
  (finCongr ((count_eq p).trans ((Fintype.card_congr e.symm).trans (Fintype.card_fin _)))).trans e

end Cryptix.CertiAkita.Quantum.Transcript

import CryptixProofs.CertiFRI.Theory.Zk.MultiRollIn

/-!
# Folding rounds past the last roll-in

The multi-arity FRI view `multiRollView rs c Q P W G` has one roll-in polynomial `W i` per
round. When the roll-ins stop after round `R` (`W i = 0` for `i > R`), the rounds past `R` only
fold: layer `R + k` is the `k`-fold fold of layer `R` (`mrLayer_add_eq_mrFoldN`). So the view of
all rounds is a function of the view of the first `R` rounds (`multiRollView_mrTrunc`):

* the layers `j < R` and the roll-ins `W (i + 1)`, `i < R`, are the same;
* layer `j ≥ R` is `mrFoldN rs R f (j - R)` for the final polynomial `f = layer_R` of the
  truncated view, and the roll-ins past `R` are `0`;
* the final polynomial is `mrFoldN rs R f (|rs| - R)`.

`mrTrunc rs R` is the list of the first `R` rounds, padded with the default round `(1, 0)`; it has
`R` rounds whatever the length of `rs`, and its arities, challenges and segment products agree
with those of `rs` below `R`. The extension map is `mrExt`; it needs `R ≤ |rs|`.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial

section Trunc

variable {K : Type*} [Field K]

/-- The first `R` rounds of `rs`, padded with `(1, 0)` past its end. -/
def mrTrunc (rs : List (ℕ × K)) (R : ℕ) : List (ℕ × K) :=
  List.ofFn fun k : Fin R => rs.getD k (1, 0)

@[simp] theorem length_mrTrunc (rs : List (ℕ × K)) (R : ℕ) : (mrTrunc rs R).length = R := by
  simp [mrTrunc]

theorem getD_mrTrunc (rs : List (ℕ × K)) {R k : ℕ} (hk : k < R) :
    (mrTrunc rs R).getD k (1, 0) = rs.getD k (1, 0) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_mrTrunc]; exact hk)]
  simp [mrTrunc]

theorem mrArity_mrTrunc (rs : List (ℕ × K)) {R k : ℕ} (hk : k < R) :
    mrArity (mrTrunc rs R) k = mrArity rs k := by
  unfold mrArity
  rw [getD_mrTrunc rs hk]

theorem mrChal_mrTrunc (rs : List (ℕ × K)) {R k : ℕ} (hk : k < R) :
    mrChal (mrTrunc rs R) k = mrChal rs k := by
  unfold mrChal
  rw [getD_mrTrunc rs hk]

theorem mrSeg_mrTrunc (rs : List (ℕ × K)) {R j i : ℕ} (hi : i ≤ R) :
    mrSeg (mrTrunc rs R) j i = mrSeg rs j i :=
  Finset.prod_congr rfl fun k hk =>
    mrArity_mrTrunc rs (by have := (Finset.mem_Ico.mp hk).2; omega)

theorem mrTrunc_pos {rs : List (ℕ × K)} (hrs : ∀ p ∈ rs, 0 < p.1) (R : ℕ) :
    ∀ p ∈ mrTrunc rs R, 0 < p.1 := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
  exact mrArity_pos hrs k

/-- The layers up to `R` only read the first `R` rounds. -/
theorem mrLayer_mrTrunc (rs : List (ℕ × K)) (R : ℕ) (c : ℕ → K) (W : ℕ → K[X]) (G : K[X])
    {j : ℕ} (hj : j ≤ R) : mrLayer (mrTrunc rs R) c W G j = mrLayer rs c W G j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mrLayer_succ, mrLayer_succ, ih (by omega), mrArity_mrTrunc rs (by omega : j < R),
      mrChal_mrTrunc rs (by omega : j < R)]

/-- `k` folding rounds of `rs` from round `a` on, without roll-ins. -/
noncomputable def mrFoldN (rs : List (ℕ × K)) (a : ℕ) (f : K[X]) : ℕ → K[X]
  | 0 => f
  | k + 1 => foldPoly (mrArity rs (a + k)) (mrChal rs (a + k)) (mrFoldN rs a f k)

/-- Past the last roll-in, the layers only fold. -/
theorem mrLayer_add_eq_mrFoldN (rs : List (ℕ × K)) (c : ℕ → K) (W : ℕ → K[X]) (G : K[X])
    {a : ℕ} (hW : ∀ i, a < i → W i = 0) (k : ℕ) :
    mrLayer rs c W G (a + k) = mrFoldN rs a (mrLayer rs c W G a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, mrLayer_succ, ih, hW (a + k + 1) (by omega), mul_zero, add_zero]
    rfl

/-- The view of all rounds of `rs` from the view of its first `R` rounds: the layers past `R`
are folds of the truncated final polynomial, the roll-ins past `R` are `0`. -/
noncomputable def mrExt (rs : List (ℕ × K)) (R : ℕ) (Q : ℕ → Set K) (P : ℕ → Finset K)
    (v : ((j : Fin (mrTrunc rs R).length) → Q j → K) ×
      ((i : Fin (mrTrunc rs R).length) → P ((i : ℕ) + 1) → K) × K[X]) :
    ((j : Fin rs.length) → Q j → K) × ((i : Fin rs.length) → P ((i : ℕ) + 1) → K) × K[X] :=
  (fun j y => if h : (j : ℕ) < (mrTrunc rs R).length then v.1 ⟨j, h⟩ y
      else (mrFoldN rs R v.2.2 ((j : ℕ) - R)).eval y.1,
    fun i y => if h : (i : ℕ) < (mrTrunc rs R).length then v.2.1 ⟨i, h⟩ y else 0,
    mrFoldN rs R v.2.2 (rs.length - R))

/-- **The view of all rounds is the extension of the view of the first `R` rounds** when there
are no roll-ins past round `R` and `R ≤ |rs|`. -/
theorem multiRollView_mrTrunc (rs : List (ℕ × K)) {R : ℕ} (hR : R ≤ rs.length) (c : ℕ → K)
    (Q : ℕ → Set K) (P : ℕ → Finset K) (W : ℕ → K[X]) (G : K[X])
    (hW : ∀ i, R < i → W i = 0) :
    multiRollView rs c Q P W G = mrExt rs R Q P (multiRollView (mrTrunc rs R) c Q P W G) := by
  have hL : ∀ j, R ≤ j →
      mrLayer rs c W G j = mrFoldN rs R (mrLayer (mrTrunc rs R) c W G R) (j - R) := by
    intro j hj
    rw [mrLayer_mrTrunc rs R c W G le_rfl, ← mrLayer_add_eq_mrFoldN rs c W G hW,
      Nat.add_sub_cancel' hj]
  refine Prod.ext (funext fun j => funext fun y => ?_)
    (Prod.ext (funext fun i => funext fun y => ?_) ?_)
  · show (mrLayer rs c W G j).eval y.1 = (if h : (j : ℕ) < (mrTrunc rs R).length then
        (mrLayer (mrTrunc rs R) c W G j).eval y.1
      else (mrFoldN rs R (mrLayer (mrTrunc rs R) c W G (mrTrunc rs R).length)
        ((j : ℕ) - R)).eval y.1)
    rw [length_mrTrunc]
    split
    · next h => rw [mrLayer_mrTrunc rs R c W G h.le]
    · next h => rw [hL j (by omega)]
  · show (W ((i : ℕ) + 1)).eval y.1 = (if h : (i : ℕ) < (mrTrunc rs R).length then
        (W ((i : ℕ) + 1)).eval y.1 else 0)
    rw [length_mrTrunc]
    split
    · rfl
    · next h => rw [hW _ (by omega), eval_zero]
  · show mrLayer rs c W G rs.length =
      mrFoldN rs R (mrLayer (mrTrunc rs R) c W G (mrTrunc rs R).length) (rs.length - R)
    rw [length_mrTrunc]
    exact hL _ hR

/-- The rescaled roll-ins of `R` layers vanish past round `R`. -/
theorem mrRescale_eq_zero {R : ℕ} (s : Fin R → K) (Wf : Fin R → K[X]) {i : ℕ} (hi : R < i) :
    mrRescale s Wf i = 0 := by
  unfold mrRescale
  exact dite_eq_right fun h => absurd h (by omega)

end Trunc

end Cryptix.CertiFRI.Zk

import CryptixProofs.CertiAkita.VerifierTree

/-!
# Success probabilities for the one-fold extractor

The unconditional denominator counts distinct response labels, so it
can be exponentially large. The additive bound instead depends on the
operational measurement gaps of the successive hybrids. Neither form
assigns a security level to the protocol.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum

open FoldExtract
open scoped Classical

variable {q : ℕ} {p : Params q} {S A : Type} [Fintype S] [Fintype A]

theorem Estimates.count_lower {U : Strategy S (Challenge p) A}
    {V : Challenge p → A → Prop} {x : State S} {mass : ℝ}
    (e : Estimates p U V x mass) [Nonempty A] :
    baseline p U V x / (Fintype.card A : ℝ)^p.count ≤ mass := by
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (pow_pos hp _), mul_comm mass]
  exact e.byCount _ (Strategy.all_labels V)

theorem Estimates.positive {U : Strategy S (Challenge p) A}
    {V : Challenge p → A → Prop} {x : State S} {mass : ℝ}
    (e : Estimates p U V x mass) (h : 4 * (p.count + 1 : ℝ) * (1 - success p U V x) < 1) :
    0 < mass := by
  have hb : 0 < baseline p U V x := sub_pos.mpr h
  exact pos_of_mul_pos_right (hb.trans_le (e.byCount _ (Strategy.all_labels V))) (by positivity)

namespace Strategy

variable {C : Type} (V : C → A → Prop) (f : C → A)

omit [Fintype A] in
theorem honest_path {n : ℕ} (cs : Fin n → C) (h : ∀ i, V (cs i) (f (cs i))) (x : State Unit) :
    (deterministic f).path V cs (f ∘ cs) x = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [path, record_deterministic _ _ _ _ _ (h 0)]
    simp only [Function.comp_apply, ↓reduceIte]
    exact ih (fun i : Fin n => cs i.succ) (fun i => h i.succ) x

/-- A deterministic responder with valid replies realizes its prescribed
history with probability one, including any predicate true on that history. -/
theorem honest_event {n : ℕ} (cs : Fin n → C) (h : ∀ i, V (cs i) (f (cs i)))
    (x : State Unit) (hx : ‖x‖ ^ 2 = 1) (ok : (Fin n → A) → Prop) (hk : ok (f ∘ cs)) :
    (deterministic f).event V cs x ok = 1 := by
  let u := deterministic f
  let w := fun a => if ok a then ‖u.path V cs a x‖ ^ 2 else 0
  have hw : w (f ∘ cs) = 1 := by
    unfold w u
    rw [ite_eq_left hk, honest_path V f cs h, hx]
  have hn : ∀ a, 0 ≤ w a := by
    intro a
    unfold w
    split <;> positivity
  apply le_antisymm
  · refine le_trans ?_ ((u.mass_le V cs x).trans_eq hx)
    apply Finset.sum_le_sum
    intro a _
    split
    · exact le_rfl
    · exact sq_nonneg _
  · calc
      1 = w (f ∘ cs) := hw.symm
      _ ≤ ∑ a, w a := Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ _)

end Strategy

/-- Normalized state in a one-dimensional workspace. -/
def initial : State Unit := WithLp.toLp 2 (fun _ => (1 : ℂ))

theorem initial_norm : ‖initial‖ ^ 2 = 1 := by
  simp [EuclideanSpace.norm_sq_eq, initial]

theorem honest_probability (p : Params q) (V : Challenge p → A → Prop)
    (f : Challenge p → A) (h : ∀ c, V c (f c))
    (ok : Challenge p → (Fin (p.count+1) → A) → Prop)
    (hk : ∀ c, ok c (f ∘ chain p c)) :
    success p (Strategy.deterministic f) V initial = 1 ∧
    probability p (Strategy.deterministic f) V initial ok = 1 := by
  constructor
  · unfold success
    simp only [Strategy.accept_deterministic _ _ _ _ (h _), initial_norm, average_const]
  · unfold probability
    exact (congrArg (average p) (funext fun c =>
      Strategy.honest_event V f _ (fun _ => h _) _ initial_norm _ (hk c))).trans (average_const _ 1)

end Cryptix.CertiAkita.Quantum

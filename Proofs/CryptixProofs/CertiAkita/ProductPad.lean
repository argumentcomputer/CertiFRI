import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Extend the answer of an oracle by an independent uniform component

Tensor the prover state with a normalized uniform register of type Z.
The second component of a product permutation preserves this register,
even with a superposition of query keys. The original workspace and
the first component of the oracle retain the same joint distribution.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom.ProductPad

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Y Z W : Type}

/-- The two answer registers are updated independently. -/
def operation (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
    (u : Y × Z) : Equiv.Perm (Y × Z) :=
  Equiv.prodCongr (op u.1) (padOp u.2)

theorem operation_blank (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
    (y₀ : Y) (z₀ : Z) (hop : ∀ y, op y y₀ = y) (hpad : ∀ z, padOp z z₀ = z)
    (u : Y × Z) : operation op padOp u (y₀,z₀) = u :=
  Prod.ext (hop u.1) (hpad u.2)

abbrev State (X Y W : Type) := X × Y × W

def layout (X Y Z W : Type) : State X (Y × Z) W ≃ State X Y W × Z where
  toFun v := ((v.1, v.2.1.1, v.2.2), v.2.1.2)
  invFun p := (p.1.1, (p.1.2.1, p.2), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def slice (ψ : QState (State X (Y × Z) W)) (z : Z) : QState (State X Y W) :=
  fun v => ψ ((layout X Y Z W).symm (v,z))

def liftStep (U : QState (State X Y W) → QState (State X Y W))
    (ψ : QState (State X (Y × Z) W)) : QState (State X (Y × Z) W) :=
  fun v => U (slice ψ v.2.1.2) ((layout X Y Z W) v).1

variable [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]

theorem lift_unitary {U : QState (State X Y W) → QState (State X Y W)}
    (h : IsUnitary U) : IsUnitary (liftStep (Z := Z) U) where
  map_add ψ φ := by
    funext v
    exact congrFun (h.map_add (slice ψ v.2.1.2) (slice φ v.2.1.2)) _
  map_smul c ψ := by
    funext v
    exact congrFun (h.map_smul c (slice ψ v.2.1.2)) _
  preserve_sqNorm ψ := by
    have slices (φ : QState (State X (Y × Z) W)) :
        sqNorm φ = ∑ z : Z, sqNorm (slice φ z) := by
      rw [sqNorm, ← Equiv.sum_comp (layout X Y Z W).symm, Fintype.sum_prod_type_right]
      rfl
    rw [slices, slices ψ]
    exact Finset.sum_congr rfl fun z _ => h.preserve_sqNorm (slice ψ z)

def embed (ψ : QState (State X Y W)) : QState (State X (Y × Z) W) :=
  fun v => ψ ((layout X Y Z W) v).1 / (Real.sqrt (Fintype.card Z : ℝ) : ℂ)

theorem lift_embed {U : QState (State X Y W) → QState (State X Y W)}
    (h : IsUnitary U) (ψ : QState (State X Y W)) :
    liftStep U (embed (Z := Z) ψ) = embed (U ψ) := by
  have component (z : Z) :
      slice (embed ψ) z = (Real.sqrt (Fintype.card Z : ℝ) : ℂ)⁻¹ • ψ := by
    funext v
    exact div_eq_inv_mul _ _
  funext v
  simp only [liftStep, component, h.map_smul, Pi.smul_apply, smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

omit [Fintype X] [Fintype Y] [Fintype W] in
theorem call (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
    (H : X → Y × Z) (ψ : QState (State X Y W)) :
    permUnitary (stdOraclePerm (operation op padOp) H) (embed ψ) =
      embed (permUnitary (stdOraclePerm op (fun x => (H x).1)) ψ) := rfl

variable [Nonempty Z]

theorem embed_norm (ψ : QState (State X Y W)) : sqNorm (embed (Z := Z) ψ) = sqNorm ψ := by
  rw [sqNorm, ← Equiv.sum_comp (layout X Y Z W).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [embed, Equiv.apply_symm_apply]
  have pos : 0 < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt pos.le,
    mul_div_cancel₀ _ pos.ne']

theorem measure_embed (ψ : QState (State X Y W)) (P : W → Prop) :
    measProb (fun v => P v.2.2) (embed (Z := Z) ψ) = measProb (fun v => P v.2.2) ψ := by
  have project : proj (fun v => P v.2.2) (embed (Z := Z) ψ) =
      embed (proj (fun v => P v.2.2) ψ) := by
    funext ⟨x,⟨y,z⟩,w⟩
    by_cases hw : P w <;> simp [proj, embed, layout, hw]
  rw [measProb, project, embed_norm]
  rfl

variable (A : Prover X Y W) (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)

/-- The new answer register contains the independently permuted padding.
The measured work register is exactly the original one. -/
def simulator : Prover X (Y × Z) W where
  init := embed A.init
  norm := (embed_norm A.init).trans A.norm
  step j := liftStep (A.step j)
  unitary j := lift_unitary (A.unitary j)

theorem run_simulator (H : X → Y × Z) (Q : ℕ) :
    runWithOracle H (simulator A).step (permOracleV (operation op padOp))
      (simulator A).init Q =
    embed (runWithOracle (fun x => (H x).1) A.step (permOracleV op) A.init Q) := by
  induction Q with
  | zero => rfl
  | succ j ih =>
    change permUnitary (stdOraclePerm (operation op padOp) H)
      (liftStep (A.step j) (runWithOracle _ _ _ _ j)) = _
    rw [ih, lift_embed (A.unitary j), call]
    rfl

theorem readout_eq (H : X → Y × Z) (Q : ℕ) (P : W → Prop) :
    measProb (fun v => P v.2.2) ((simulator A).step Q
      (runWithOracle H (simulator A).step (permOracleV (operation op padOp))
        (simulator A).init Q)) =
    measProb (fun a => P a.2.2)
      (A.step Q (runWithOracle (fun x => (H x).1) A.step (permOracleV op) A.init Q)) := by
  rw [run_simulator]
  have step : (simulator (Z := Z) A).step Q = liftStep (A.step Q) := rfl
  rw [step, lift_embed (A.unitary Q), measure_embed]

variable [DecidableEq X]

omit [Fintype W] in
/-- Projection of the uniformly sampled product-valued function.
This also holds with an empty index set. -/
theorem average_fst (r : (X → Y) → ℝ) :
    (1 / (Fintype.card (X → Y × Z) : ℝ)) * ∑ H : X → Y × Z, r (fun x => (H x).1) =
      (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H : X → Y, r H := by
  let e := Equiv.arrowProdEquivProdArrow X (fun _ => Y) (fun _ => Z)
  have pos : 0 < (Fintype.card (X → Z) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type_right]
  change 1 / _ * (∑ _ : X → Z, ∑ H : X → Y, r H) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div,
    mul_inv, mul_assoc _ _ (Fintype.card (X → Z) : ℝ), inv_mul_cancel₀ pos.ne', mul_one, one_div]

/-- An arbitrary event on the original measured workspace and the
entire first component of the sampled oracle keeps its probability.
The simulation also preserves the final unitary at index Q. -/
theorem probability_eq (Q : ℕ) (P : W → (X → Y) → Prop) :
    probability A op Q P = probability (simulator (Z := Z) A) (operation op padOp) Q
      (fun w H => P w (fun x => (H x).1)) := by
  let r (H : X → Y) := measProb (fun v => P v.2.2 H)
    (A.step Q (runWithOracle H A.step (permOracleV op) A.init Q))
  unfold probability
  refine (average_fst (Z := Z) r).symm.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  exact (readout_eq A op padOp H Q (fun w => P w (fun x => (H x).1))).symm

end Cryptix.CertiAkita.Qrom.ProductPad

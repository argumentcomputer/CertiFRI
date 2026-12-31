import CryptixProofs.CertiAkita.VectorOracle

/-!
# One vector query per indexed quantum query

The selected answer lane holds the scalar register. A coherent swap
with that lane identifies the remaining registers with a full vector
of uniform ancillas. Lift each prover unitary through this same change
of basis, so that the swaps immediately before and after adjacent
queries are part of the unitary between them. Every unselected lane
stays uniform under its permutation. The layout preserves the measured
work register, including at zero calls and after the final unitary.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom.VectorSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Y W : Type} {k : ℕ}

abbrev Scalar (X Y W : Type) (k : ℕ) := (X × Fin k) × Y × W
abbrev Vector (X Y W : Type) (k : ℕ) := X × (Fin k → Y) × Fin k × Y × W

/-- Exchange the lane at the coherently chosen index with the saved
scalar register and present the result as a pair of registers. -/
def layout (X Y W : Type) (k : ℕ) : Vector X Y W k ≃ Scalar X Y W k × (Fin k → Y) where
  toFun
    | (x, b, i, y, w) => (((x,i), b i, w), Function.update b i y)
  invFun
    | (((x,i), y, w), b) => (x, Function.update b i y, i, b i, w)
  left_inv := by
    rintro ⟨x,b,i,y,w⟩
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  right_inv := by
    rintro ⟨⟨⟨x,i⟩,y,w⟩,b⟩
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

def slice (ψ : QState (Vector X Y W k)) (b : Fin k → Y) : QState (Scalar X Y W k) :=
  fun a => ψ ((layout X Y W k).symm (a,b))

/-- Act on the scalar prover's registers with the ancillas held fixed.
The layout and this lifted gate are independent of the sampled oracle. -/
def liftStep (U : QState (Scalar X Y W k) → QState (Scalar X Y W k))
    (ψ : QState (Vector X Y W k)) : QState (Vector X Y W k) :=
  fun v => U (slice ψ ((layout X Y W k) v).2) ((layout X Y W k) v).1

private theorem slice_lift (U : QState (Scalar X Y W k) → QState (Scalar X Y W k))
    (ψ : QState (Vector X Y W k)) (b : Fin k → Y) :
    slice (liftStep U ψ) b = U (slice ψ b) := by
  funext a
  simp only [slice, liftStep, Equiv.apply_symm_apply]

variable [Fintype X] [Fintype Y] [Fintype W]

private theorem slices (ψ : QState (Vector X Y W k)) :
    sqNorm ψ = ∑ b : Fin k → Y, sqNorm (slice ψ b) := by
  rw [sqNorm, ← Equiv.sum_comp (layout X Y W k).symm, Fintype.sum_prod_type_right]
  rfl

theorem lift_unitary {U : QState (Scalar X Y W k) → QState (Scalar X Y W k)}
    (h : IsUnitary U) : IsUnitary (liftStep U) where
  map_add ψ φ := by
    funext v
    let b := ((layout X Y W k) v).2
    exact congrFun (h.map_add (slice ψ b) (slice φ b)) _
  map_smul c ψ := by
    funext v
    exact congrFun (h.map_smul c (slice ψ ((layout X Y W k) v).2)) _
  preserve_sqNorm ψ := by
    rw [slices, slices ψ]
    simp only [slice_lift, h.preserve_sqNorm]

/-- Tensor with the uniform ancilla state and swap the scalar answer
into the selected lane of the public vector answer register. -/
def embed (ψ : QState (Scalar X Y W k)) : QState (Vector X Y W k) :=
  fun v => ψ ((layout X Y W k) v).1 / (Real.sqrt (Fintype.card (Fin k → Y) : ℝ) : ℂ)

omit [Fintype X] [Fintype W] in
private theorem slice_embed (ψ : QState (Scalar X Y W k)) (b : Fin k → Y) :
    slice (embed ψ) b = (Real.sqrt (Fintype.card (Fin k → Y) : ℝ) : ℂ)⁻¹ • ψ := by
  funext a
  simp only [slice, embed, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem lift_embed {U : QState (Scalar X Y W k) → QState (Scalar X Y W k)}
    (h : IsUnitary U) (ψ : QState (Scalar X Y W k)) :
    liftStep U (embed ψ) = embed (U ψ) := by
  funext v
  simp only [liftStep, slice_embed, h.map_smul, Pi.smul_apply, smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

omit [Fintype X] [Fintype W] in
/-- A single componentwise call has the required effect for *each*
oracle and each state. The permutation need not be self-inverse. -/
theorem call (op : Y → Equiv.Perm Y) (H : X × Fin k → Y)
    (ψ : QState (Scalar X Y W k)) :
    permUnitary (stdOraclePerm (VectorOracle.operation op) (Function.curry H)) (embed ψ) =
      embed (permUnitary (stdOraclePerm op H) ψ) := by
  funext ⟨x,b,i,y,w⟩
  rfl

variable [Nonempty Y]

theorem embed_norm (ψ : QState (Scalar X Y W k)) : sqNorm (embed ψ) = sqNorm ψ := by
  rw [sqNorm, ← Equiv.sum_comp (layout X Y W k).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [embed, Equiv.apply_symm_apply]
  have pos : 0 < (Fintype.card (Fin k → Y) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt pos.le,
    mul_div_cancel₀ _ pos.ne']

theorem measure_embed (ψ : QState (Scalar X Y W k)) (P : W → Prop) :
    measProb (fun v => P v.2.2.2.2) (embed ψ) = measProb (fun a => P a.2.2) ψ := by
  have project : proj (fun v => P v.2.2.2.2) (embed ψ) =
      embed (proj (fun a => P a.2.2) ψ) := by
    funext ⟨x,b,i,y,w⟩
    by_cases hw : P w <;> simp [proj, embed, layout, hw]
  rw [measProb, project, embed_norm]
  rfl

variable (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y)

/-- A prover that uses exactly the original number of queries. -/
def simulator : Prover X (Fin k → Y) (Fin k × Y × W) where
  init := embed A.init
  norm := (embed_norm A.init).trans A.norm
  step j := liftStep (A.step j)
  unitary j := lift_unitary (A.unitary j)

theorem run_simulator (H : X × Fin k → Y) (Q : ℕ) :
    runWithOracle (Function.curry H) (simulator A).step (permOracleV (VectorOracle.operation op))
        (simulator A).init Q =
      embed (runWithOracle H A.step (permOracleV op) A.init Q) := by
  induction Q with
  | zero => rfl
  | succ j ih =>
    change permUnitary (stdOraclePerm (VectorOracle.operation op) (Function.curry H))
      (liftStep (A.step j) (runWithOracle _ _ _ _ j)) = _
    rw [ih, lift_embed (A.unitary j), call]
    rfl

/-- The final measured probability for each fixed oracle. -/
theorem readout_eq (H : X × Fin k → Y) (Q : ℕ) (P : W → Prop) :
    measProb (fun v => P v.2.2.2.2) ((simulator A).step Q
      (runWithOracle (Function.curry H) (simulator A).step (permOracleV (VectorOracle.operation op))
        (simulator A).init Q)) =
    measProb (fun a => P a.2.2) (A.step Q (runWithOracle H A.step (permOracleV op) A.init Q)) := by
  rw [run_simulator]
  have step : (simulator A).step Q = liftStep (A.step Q) := rfl
  rw [step, lift_embed (A.unitary Q), measure_embed]

variable [DecidableEq X]

/-- Arbitrary readout events may depend on the entire vector oracle
as well as on the original measured workspace. -/
theorem probability_eq (Q : ℕ) (P : W → (X → Fin k → Y) → Prop) :
    probability A op Q (fun w H => P w (Function.curry H)) =
      probability (simulator A) (VectorOracle.operation op) Q (fun s H => P s.2.2 H) := by
  let e := Equiv.curry X (Fin k) Y
  unfold probability
  rw [Fintype.card_congr e]
  congr 1
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun H _ => ?_
  exact readout_eq A op H Q (fun w => P w (e H))

variable [DecidableEq Y]

/-- A measured key chooses one marked vector. The blank property is
used only by the subsequent classical verifier in `single_query`. -/
theorem vector_query_bound (key : W → X) (mark : X → (Fin k → Y) → Prop)
    {ε : ℝ} (rate : ∀ x, FractionLE (mark x) ε) (hε : 0 ≤ ε)
    (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (Q : ℕ) :
    probability A op Q (fun w H => mark (key w) (fun i => H (key w,i))) ≤
      16 * ((Q+2 : ℕ) : ℝ)^2 * ε + 2 / Fintype.card (Fin k → Y) := by
  have blank (b : Fin k → Y) : VectorOracle.operation op b (fun _ => y₀) = b := by
    funext i
    exact hop (b i)
  exact (probability_eq A op Q (fun w H => mark (key w) (H (key w)))).trans_le
    (single_query (fun s : Fin k × Y × W => key s.2.2) mark rate hε
      (simulator A) (VectorOracle.operation op) x₀ (fun _ => y₀) blank Q)

end Cryptix.CertiAkita.Qrom.VectorSingle

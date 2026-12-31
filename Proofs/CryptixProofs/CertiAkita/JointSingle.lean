import CryptixProofs.CertiAkita.JointOracle

/-!
# One coherent query per domain for a tagged oracle

A controlled permutation exchanges both the key and answer registers
of the original query with the selected lane. The unused reply register
is uniform and is invariant under every answer permutation. Between
rounds, undo the layout, perform the prover's unitary with all ancillary
registers fixed and apply the layout again. This works in superposition,
without observing the tag, for every pair of oracle functions.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom.JointSingle

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Z Y W : Type}

abbrev Work (X Z Y W : Type) := (X ⊕ Z) × Y × W
abbrev Aux (X Z Y : Type) := (X × Z) × (Y × Y)
abbrev Reg (X Z Y W : Type) := JointReg X Z Y (Work X Z Y W)

/-- In the first branch the X,Y pair is the original query.
In the second branch it is the Z,Y pair. The saved tagged key
contains the auxiliary address displaced by the swap. -/
def layout (X Z Y W : Type) : Reg X Z Y W ≃ Work X Z Y W × Aux X Z Y where
  toFun
    | (x,b,z,d,.inl i,r,w) => ((.inl x,b,w),(i,z),r,d)
    | (x,b,z,d,.inr j,r,w) => ((.inr z,d,w),(x,j),b,r)
  invFun
    | ((.inl x,b,w),(i,z),r,d) => (x,b,z,d,.inl i,r,w)
    | ((.inr z,d,w),(x,j),b,r) => (x,b,z,d,.inr j,r,w)
  left_inv := by rintro ⟨x,b,z,d,(_|_),r,w⟩ <;> rfl
  right_inv := by rintro ⟨⟨(_|_),b,w⟩,⟨i,z⟩,r,d⟩ <;> rfl

def slice (ψ : QState (Reg X Z Y W)) (aux : Aux X Z Y) : QState (Work X Z Y W) :=
  fun a => ψ ((layout X Z Y W).symm (a,aux))

def liftStep (U : QState (Work X Z Y W) → QState (Work X Z Y W))
    (ψ : QState (Reg X Z Y W)) : QState (Reg X Z Y W) :=
  fun v => U (slice ψ ((layout X Z Y W) v).2) ((layout X Z Y W) v).1

private theorem slice_lift (U : QState (Work X Z Y W) → QState (Work X Z Y W))
    (ψ : QState (Reg X Z Y W)) (b : Aux X Z Y) :
    slice (liftStep U ψ) b = U (slice ψ b) := by
  funext a
  simp only [slice,liftStep,Equiv.apply_symm_apply]

variable [Fintype X] [Fintype Z] [Fintype Y] [Fintype W]

private theorem slices (ψ : QState (Reg X Z Y W)) :
    sqNorm ψ = ∑ b : Aux X Z Y, sqNorm (slice ψ b) := by
  rw [sqNorm,← Equiv.sum_comp (layout X Z Y W).symm,Fintype.sum_prod_type_right]
  rfl

theorem lift_unitary {U : QState (Work X Z Y W) → QState (Work X Z Y W)}
    (h : IsUnitary U) : IsUnitary (liftStep U) where
  map_add ψ φ := by
    funext v
    let b := ((layout X Z Y W) v).2
    exact congrFun (h.map_add (slice ψ b) (slice φ b)) _
  map_smul c ψ := by
    funext v
    exact congrFun (h.map_smul c (slice ψ ((layout X Z Y W) v).2)) _
  preserve_sqNorm ψ := by
    rw [slices,slices ψ]
    simp only [slice_lift,h.preserve_sqNorm]

/-- The two extra keys are fixed, while the two extra answer registers
are in the normalized uniform state on Y × Y. -/
def embed (x₀ : X) (z₀ : Z) (ψ : QState (Work X Z Y W)) : QState (Reg X Z Y W) :=
  fun v =>
    let a := layout X Z Y W v
    if a.2.1 = (x₀,z₀) then ψ a.1 / (Real.sqrt (Fintype.card (Y × Y) : ℝ) : ℂ) else 0

omit [Fintype X] [Fintype Z] [Fintype W] in
private theorem slice_embed (x₀ : X) (z₀ : Z) (ψ : QState (Work X Z Y W))
    (b : Aux X Z Y) :
    slice (embed x₀ z₀ ψ) b =
      (if b.1 = (x₀,z₀) then (Real.sqrt (Fintype.card (Y × Y) : ℝ) : ℂ)⁻¹ else 0) • ψ := by
  funext a
  simp only [slice,embed,Equiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  split <;> simp

theorem lift_embed (x₀ : X) (z₀ : Z)
    {U : QState (Work X Z Y W) → QState (Work X Z Y W)}
    (h : IsUnitary U) (ψ : QState (Work X Z Y W)) :
    liftStep U (embed x₀ z₀ ψ) = embed x₀ z₀ (U ψ) := by
  funext v
  simp only [liftStep,slice_embed,h.map_smul,Pi.smul_apply,smul_eq_mul,embed]
  split <;> simp [div_eq_inv_mul]

/-- The simultaneous effect of a left call followed by a right call
with the identity unitary in between. -/
def both (op : Y → Equiv.Perm Y) (H : X → Y) (G : Z → Y)
    (ψ : QState (Reg X Z Y W)) : QState (Reg X Z Y W) :=
  fun s => ψ (s.1,(op (H s.1)).symm s.2.1,s.2.2.1,(op (G s.2.2.1)).symm s.2.2.2.1,s.2.2.2.2)

omit [Fintype X] [Fintype Z] [Fintype W] in
theorem call (op : Y → Equiv.Perm Y) (x₀ : X) (z₀ : Z) (H : X → Y) (G : Z → Y)
    (ψ : QState (Work X Z Y W)) :
    both op H G (embed x₀ z₀ ψ) =
      embed x₀ z₀ (permUnitary (stdOraclePerm op (Sum.elim H G)) ψ) := by
  funext ⟨x,b,z,d,tag,r,w⟩
  cases tag <;> rfl

theorem embed_norm (x₀ : X) (z₀ : Z) (ψ : QState (Work X Z Y W)) :
    sqNorm (embed x₀ z₀ ψ) = sqNorm ψ := by
  cases isEmpty_or_nonempty Y with
  | inl _ =>
    simp [sqNorm,Work,Reg,JointReg]
  | inr _ =>
    rw [sqNorm,← Equiv.sum_comp (layout X Z Y W).symm,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (x₀,z₀)]
    · simp only [embed,Equiv.apply_symm_apply,ite_true]
      have pos : 0 < (Fintype.card (Y × Y) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,norm_div,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt pos.le,
        mul_div_cancel₀ _ pos.ne']
    · intro b _ ne
      simp [embed,ne]
    · simp

theorem measure_embed (x₀ : X) (z₀ : Z) (ψ : QState (Work X Z Y W)) (P : W → Prop) :
    measProb (fun v => P v.2.2.2.2.2.2) (embed x₀ z₀ ψ) =
      measProb (fun a => P a.2.2) ψ := by
  have project : proj (fun v => P v.2.2.2.2.2.2) (embed x₀ z₀ ψ) =
      embed x₀ z₀ (proj (fun a => P a.2.2) ψ) := by
    funext ⟨x,b,z,d,t,r,w⟩
    cases t <;> by_cases hw : P w <;> simp [proj,embed,layout,hw]
  rw [measProb,project,embed_norm]
  rfl

variable (A : Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (z₀ : Z)

/-- One step for each original step, with an oracle-independent change
of basis. The final change of basis does not affect the measured W. -/
def simulator : Joint X Z Y (Work X Z Y W) where
  init := embed x₀ z₀ A.init
  norm := (embed_norm _ _ _).trans A.norm
  before j := liftStep (A.step j)
  between _ := id
  unit_before j := lift_unitary (A.unitary j)
  unit_between _ := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

def output (H : X → Y) (G : Z → Y) (j : ℕ) : QState (Reg X Z Y W) :=
  let M := (simulator A x₀ z₀).left op G
  M.step j (runWithOracle H M.step (permOracleV op) M.init j)

theorem output_succ (H : X → Y) (G : Z → Y) (j : ℕ) :
    output A op x₀ z₀ H G (j+1) =
      liftStep (A.step (j+1)) (both op H G (output A op x₀ z₀ H G j)) :=
  rfl

/-- After every completed round the encoded state agrees amplitude
by amplitude. This remains true after the final prover unitary. -/
theorem simulation (H : X → Y) (G : Z → Y) (Q : ℕ) :
    output A op x₀ z₀ H G Q =
      embed x₀ z₀ (A.step Q (runWithOracle (Sum.elim H G) A.step (permOracleV op) A.init Q)) := by
  induction Q with
  | zero => exact lift_embed x₀ z₀ (A.unitary 0) A.init
  | succ j ih =>
    rw [output_succ,ih,call,lift_embed x₀ z₀ (A.unitary _)]
    rfl

/-- Each fixed pair of functions induces the exact same measured
workspace distribution, including when no query is made. -/
theorem pointwise (Q : ℕ) (H : X → Y) (G : Z → Y) (P : W → Prop) :
    let M := (simulator A x₀ z₀).left op G
    measProb (fun a => P a.2.2)
      (A.step Q (runWithOracle (Sum.elim H G) A.step (permOracleV op) A.init Q)) =
    measProb (fun s => P s.2.2.2.2.2.2)
      (M.step Q (runWithOracle H M.step (permOracleV op) M.init Q)) := by
  change _ = measProb _ (output A op x₀ z₀ H G Q)
  rw [simulation,measure_embed]

private def join (X Z Y : Type) : (Z → Y) × (X → Y) ≃ ((X ⊕ Z) → Y) :=
  (Equiv.prodComm _ _).trans (Equiv.sumArrowEquivProdArrow X Z Y).symm

variable [DecidableEq X] [DecidableEq Z]

/-- Each tagged query costs exactly one call per domain. The event
may inspect the final workspace and the entire original function.
Only the bijection between functions on a sum and pairs of functions
is used in the averaging step. -/
theorem probability_eq (Q : ℕ) (P : W → ((X ⊕ Z) → Y) → Prop) :
    probability A op Q P =
      (simulator A x₀ z₀).probability₂ op Q
        (fun w H G => P w.2.2 (Sum.elim H G)) := by
  unfold Joint.probability₂ probability
  rw [← Equiv.sum_comp (join X Z Y),Fintype.sum_prod_type,
    ← Fintype.card_congr (join X Z Y),Fintype.card_prod,Nat.cast_mul,
    ← Finset.mul_sum,← mul_assoc,one_div,one_div,one_div,mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun H _ => ?_
  exact pointwise A op x₀ z₀ Q H G (fun w => P w (Sum.elim H G))

end Cryptix.CertiAkita.Qrom.JointSingle

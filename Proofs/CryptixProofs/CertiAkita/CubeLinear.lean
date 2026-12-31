import CryptixProofs.CertiAkita.CubeOperator

/-!
# Operator norm and coin count for the palindrome

The real Hilbert-space form applies to the complex quantum workspace
by restriction of scalars. The number of independently sampled words
counts the two subtrees once each. Replaying a subtree uses the same
coins again.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Seed → H → H)
  (ortho : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)

variable (ds : List Axis) (c : Seed) (u : Coins ds)

def operator : H →L[ℝ] H :=
  let L : H →ₗ[ℝ] H := {
    toFun := action P ds c u
    map_add' := fun x y => by
      apply ext_inner_left ℝ
      intro z
      rw [self_adjoint P ortho,inner_add_right,inner_add_right,
        self_adjoint P ortho ds c u z x,self_adjoint P ortho ds c u z y]
    map_smul' := fun r x => by
      apply ext_inner_left ℝ
      intro z
      change inner ℝ z (action P ds c u (r • x)) = inner ℝ z (r • action P ds c u x)
      rw [self_adjoint P ortho,real_inner_smul_right,real_inner_smul_right,
        self_adjoint P ortho ds c u z x] }
  L.mkContinuous 1 (fun x => (contraction P ortho ds c u x).trans_eq (one_mul _).symm)

theorem operator_apply (x : H) :
    operator P ortho ds c u x = action P ds c u x := rfl

theorem operator_positive : (operator P ortho ds c u).IsPositive := by
  refine ⟨fun x y => (self_adjoint P ortho ds c u x y).symm,?_⟩
  intro x
  change 0 ≤ inner ℝ (action P ds c u x) x
  rw [real_inner_comm]
  exact positive P ortho ds c u x

theorem operator_bound : ‖operator P ortho ds c u‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun x => (contraction P ortho ds c u x).trans_eq (one_mul _).symm)

theorem operator_adjoint [CompleteSpace H] :
    IsSelfAdjoint (operator P ortho ds c u) :=
  (operator_positive P ortho ds c u).isSelfAdjoint

end Operator

theorem coins_card (ds : List Axis) :
    Fintype.card (Coins ds) = Fintype.card Qrom.Word ^ (2^ds.length-1) := by
  induction ds with
  | nil => change 1 = _; simp
  | cons i ds ih =>
    have step : Fintype.card (Coins (i :: ds)) =
        Fintype.card Qrom.Word * Fintype.card (Coins ds × Coins ds) :=
      Fintype.card_prod _ _
    have positive : 0 < 2^ds.length := by positivity
    have pow : 2^(i :: ds).length-1 = 1 + ((2^ds.length-1) + (2^ds.length-1)) := by
      rw [List.length_cons,pow_succ]
      omega
    rw [step,Fintype.card_prod,ih,pow,pow_add,pow_one,pow_add]

theorem coins_eight :
    Fintype.card (Seed × Coins axes) = Fintype.card Qrom.Word ^ 263 := by
  have seeds : Fintype.card Seed = Fintype.card Qrom.Word ^ 8 := by
    change Fintype.card (Fin 8 → Qrom.Word) = _
    rw [Fintype.card_fun,Fintype.card_fin 8]
  rw [Fintype.card_prod,seeds,coins_card,←pow_add]
  exact congrArg (fun n : ℕ => Fintype.card Qrom.Word ^ n)
    (show 8+(2^axes.length-1) = 263 by rw [axes,List.length_finRange];decide)

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

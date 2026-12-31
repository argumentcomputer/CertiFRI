import CryptixProofs.CertiAkita.Cube

/-!
# Positive self-adjoint contractions from one reversible workspace

The palindrome acts sequentially on a single vector. Its quadratic
form is exactly the squared norm after the half word. This allows
one to stop after the central projection when only the probability
of coherent success is needed.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Seed → H → H)
  (ortho : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)

def action (ds : List Axis) (c : Seed) (u : Coins ds) (x : H) :=
  sequential P x (word ds c u)

def energy (ds : List Axis) (c : Seed) (u : Coins ds) (x : H) :=
  inner ℝ x (action P ds c u x)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem action_step (i : Axis) (ds : List Axis) (c : Seed) (a : Qrom.Word)
    (l r : Coins ds) (x : H) :
    action P (i :: ds) c (a,l,r) x =
      action P ds c l (action P ds (Pair.replace i c a) r (action P ds c l x)) := by
  simp only [action,word,sequential,List.foldl_append]

include ortho

private theorem component (c : Seed) (x y : H) :
    inner ℝ (P c x) y = inner ℝ (P c x) (P c y) := by
  have h := ortho c x y
  rw [inner_sub_right] at h
  exact sub_eq_zero.mp h

theorem projection_adj (c : Seed) (x y : H) :
    inner ℝ x (P c y) = inner ℝ (P c x) y := by
  rw [real_inner_comm,component P ortho,real_inner_comm,←component P ortho]

theorem projection_sq (c : Seed) (x : H) :
    inner ℝ x (P c x) = ‖P c x‖^2 := by
  rw [projection_adj P ortho,component P ortho,real_inner_self_eq_norm_sq]

theorem self_adjoint (ds : List Axis) (c : Seed) (u : Coins ds) (x y : H) :
    inner ℝ x (action P ds c u y) = inner ℝ (action P ds c u x) y := by
  induction ds generalizing c x y with
  | nil => exact projection_adj P ortho c x y
  | cons i ds ih =>
    obtain ⟨a,l,r⟩ := u
    rw [action_step,action_step,ih,ih,ih]

theorem half_energy (ds : List Axis) (c : Seed) (u : Coins ds) (x : H) :
    energy P ds c u x = ‖sequential P x (half ds c u)‖^2 := by
  induction ds generalizing c x with
  | nil => exact projection_sq P ortho c x
  | cons i ds ih =>
    obtain ⟨a,l,r⟩ := u
    change inner ℝ x (action P (i :: ds) c (a,l,r) x) = _
    rw [action_step,self_adjoint P ortho]
    change energy P ds (Pair.replace i c a) r (action P ds c l x) = _
    rw [ih]
    simp only [half,sequential,List.foldl_append,action]

theorem positive (ds : List Axis) (c : Seed) (u : Coins ds) (x : H) :
    0 ≤ energy P ds c u x := by
  rw [half_energy P ortho]
  exact sq_nonneg _

theorem contract_sequence (cs : List Seed) (x : H) : ‖sequential P x cs‖ ≤ ‖x‖ := by
  induction cs generalizing x with
  | nil => exact le_rfl
  | cons c cs ih =>
    refine (ih (P c x)).trans ?_
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (sub_nonneg.mp ((residual_sq P ortho c x) ▸ sq_nonneg _))

theorem contraction (ds : List Axis) (c : Seed) (u : Coins ds) (x : H) :
    ‖action P ds c u x‖ ≤ ‖x‖ :=
  contract_sequence P ortho _ x

theorem energy_le (ds : List Axis) (c : Seed) (u : Coins ds) (x : H) :
    energy P ds c u x ≤ ‖x‖^2 := by
  rw [half_energy P ortho]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (contract_sequence P ortho _ x)

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

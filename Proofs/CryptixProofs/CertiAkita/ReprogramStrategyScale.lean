import CryptixProofs.CertiAkita.ReprogramStrategyBound
import CryptixProofs.CertiAkita.ReadoutBridge

/-!
# Normalized inputs with exact branch weights

The initial prover state supplies a unit vector on a branch of mass
zero. That branch receives coefficient zero in every identity. No
choice of seed is used to prepare the normalized state.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Y W Seed Reply : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W]
  (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (P : W → (X → Y) → Prop)
  (H : X → Y) (slot : Slot Q) (x : X)
  (answer : Seed → Y) (read : Seed → Space X Y W → Reply) (f : Seed → Reply → Prop)
  (seed : Seed)

def normalized : Quantum.State (Space X Y W) :=
  let v := state A op Q key H slot x
  if v = 0 then euclidean A.init else Quantum.Strategy.unitBranch v

theorem normalized_unit : ‖normalized A op Q key H slot x‖ ^ 2 = 1 := by
  unfold normalized
  dsimp only
  split
  · rw [euclidean_sq]
    exact A.norm
  · next h => exact Quantum.Strategy.unitBranch_norm h

theorem normalized_norm : ‖normalized A op Q key H slot x‖ = 1 := by
  have h := normalized_unit A op Q key H slot x
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp (by rwa [one_pow])

theorem state_factor :
    state A op Q key H slot x =
      (‖state A op Q key H slot x‖ : ℂ) • normalized A op Q key H slot x := by
  unfold normalized
  dsimp only
  split
  · next zero => simp [zero]
  · next ne =>
    rw [Quantum.Strategy.unitBranch,smul_smul,mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ne)),one_smul]

theorem scaled_accept :
    ‖(strategy A op Q H slot x answer read).accept f seed (state A op Q key H slot x)‖ ^ 2 =
      mass A op Q key H slot x *
        ‖(strategy A op Q H slot x answer read).accept f seed
          (normalized A op Q key H slot x)‖ ^ 2 := by
  rw [state_factor A op Q key H slot x,Quantum.Strategy.accept_smul,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_pow,state_mass]

theorem trial_le_scaled (covers : ∀ t,
    accept key P x (Function.update H x (answer seed)) t → f seed (read seed t)) :
    measProb (accept key P x (Function.update H x (answer seed)))
      (trial A op Q H x (answer seed) slot) ≤
      mass A op Q key H slot x *
        ‖(strategy A op Q H slot x answer read).accept f seed
          (normalized A op Q key H slot x)‖ ^ 2 :=
  (trial_le_accept A op Q key P H slot x answer read f seed covers).trans_eq
    (scaled_accept A op Q key H slot x answer read f seed)

end Cryptix.CertiAkita.Qrom.Reprogram

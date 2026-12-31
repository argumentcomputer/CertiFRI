import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Two independent quantum oracle domains

The prover holds both query registers in the same state. Each of Q
rounds queries the prefix oracle and then the terminal oracle, with
arbitrary unitaries before, between and after the calls. Conditioning
on either entire function gives a usual Q-query experiment against the
other domain. The measured work register and its event are unchanged.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Qrom
open scoped Classical

abbrev JointReg (X Z Y W : Type) := X × Y × Z × Y × W

structure Joint (X Z Y W : Type) [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] where
  init : QState (JointReg X Z Y W)
  norm : IsUnitState init
  before : ℕ → QState (JointReg X Z Y W) → QState (JointReg X Z Y W)
  between : ℕ → QState (JointReg X Z Y W) → QState (JointReg X Z Y W)
  unit_before : ∀ k, IsUnitary (before k)
  unit_between : ∀ k, IsUnitary (between k)

namespace Joint

variable {X Z Y W : Type}

private def flip (s : JointReg X Z Y W) : JointReg Z X Y W :=
  (s.2.2.1,s.2.2.2.1,s.1,s.2.1,s.2.2.2.2)

private def swap : JointReg X Z Y W ≃ JointReg Z X Y W :=
  ⟨flip,flip,fun _ => rfl,fun _ => rfl⟩

private def move (ψ : QState (JointReg X Z Y W)) : QState (JointReg Z X Y W) :=
  fun s => ψ (flip s)

variable [Fintype X] [Fintype Z] [Fintype Y] [Fintype W]

private theorem move_norm (ψ : QState (JointReg X Z Y W)) : sqNorm (move ψ) = sqNorm ψ :=
  Equiv.sum_comp swap.symm (fun s => ‖ψ s‖ ^ 2)

private theorem conjugate {U : QState (JointReg X Z Y W) → QState (JointReg X Z Y W)}
    (hU : IsUnitary U) :
    IsUnitary (fun ψ : QState (JointReg Z X Y W) => move (U (move ψ))) where
  map_add ψ φ := by
    change move (U (move ψ + move φ)) = _
    rw [hU.map_add]
    rfl
  map_smul a ψ := by
    change move (U (a • move ψ)) = _
    rw [hU.map_smul]
    rfl
  preserve_sqNorm ψ := by rw [move_norm, hU.preserve_sqNorm,move_norm]

variable (A : Joint X Z Y W) (op : Y → Equiv.Perm Y)

/-- With G fixed its call is an ordinary unitary between calls to H. -/
private def after (G : Z → Y) : ℕ → QState (JointReg X Z Y W) → QState (JointReg X Z Y W)
  | 0 => id
  | i+1 => fun ψ => move (permUnitary (stdOraclePerm op G) (move (A.between i ψ)))

private theorem unit_after (G : Z → Y) (i : ℕ) : IsUnitary (A.after op G i) := by
  cases i with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ i =>
    exact (conjugate (isUnitary_permUnitary
      (stdOraclePerm (W_rest := X × Y × W) op G))).comp (A.unit_between i)

def left (G : Z → Y) : Prover X Y (Z × Y × W) where
  init := A.init
  norm := A.norm
  step i := A.before i ∘ A.after op G i
  unitary i := (A.unit_before i).comp (A.unit_after op G i)

/-- Fix H and exchange the two query registers. On the final step
there is only the prover's last unitary, with no further oracle calls. -/
def right (Q : ℕ) (H : X → Y) : Prover Z Y (X × Y × W) where
  init := move A.init
  norm := (move_norm A.init).trans A.norm
  step i ψ := move (if i < Q then
      A.between i (permUnitary (stdOraclePerm op H) (A.before i (move ψ)))
    else A.before i (move ψ))
  unitary i := by
    by_cases h : i < Q
    · simp only [h, ↓reduceIte]
      exact conjugate ((A.unit_between i).comp
        ((isUnitary_permUnitary (stdOraclePerm op H)).comp (A.unit_before i)))
    · simp only [h, ↓reduceIte]
      exact conjugate (A.unit_before i)

private theorem runs (Q : ℕ) (H : X → Y) (G : Z → Y) (n : ℕ) (hn : n ≤ Q) :
    runWithOracle G (A.right op Q H).step (permOracleV op) (A.right op Q H).init n =
    move (A.after op G n (runWithOracle H (A.left op G).step (permOracleV op) A.init n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runWithOracle, ih (Nat.le_of_succ_le hn)]
    simp only [right, show n < Q from hn, ↓reduceIte]
    rfl

private theorem pointwise (Q : ℕ) (H : X → Y) (G : Z → Y) (P : W → Prop) :
    measProb (fun s => P s.2.2.2.2)
      ((A.left op G).step Q (runWithOracle H (A.left op G).step (permOracleV op) A.init Q)) =
    measProb (fun s => P s.2.2.2.2)
      ((A.right op Q H).step Q
        (runWithOracle G (A.right op Q H).step (permOracleV op) (A.right op Q H).init Q)) := by
  rw [runs A op Q H G Q le_rfl]
  let ψ := (A.left op G).step Q (runWithOracle H (A.left op G).step (permOracleV op) A.init Q)
  have eq : (A.right op Q H).step Q
      (move (A.after op G Q (runWithOracle H (A.left op G).step (permOracleV op) A.init Q))) =
        move ψ := by
    simp only [right,lt_self_iff_false,↓reduceIte]
    rfl
  rw [eq]
  exact (move_norm (proj (fun s => P s.2.2.2.2) ψ)).symm

variable [DecidableEq X] [DecidableEq Z]

/-- Uniform independent functions. Independence is between domains,
not between the prover's output and either oracle. -/
def probability₂ (Q : ℕ) (P : W → (X → Y) → (Z → Y) → Prop) : ℝ :=
  (1 / (Fintype.card (Z → Y) : ℝ)) * ∑ G : Z → Y,
    probability (A.left op G) op Q (fun w H => P w.2.2 H G)

theorem exchange (Q : ℕ) (P : W → (X → Y) → (Z → Y) → Prop) :
    A.probability₂ op Q P =
      (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H : X → Y,
        probability (A.right op Q H) op Q (fun w G => P w.2.2 H G) := by
  unfold probability₂ probability
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm, Finset.sum_comm]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun G _ => ?_
  exact A.pointwise op Q H G (fun w => P w H G)

end Joint
end Cryptix.CertiAkita.Qrom

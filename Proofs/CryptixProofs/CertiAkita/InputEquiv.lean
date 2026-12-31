import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Relabel a finite quantum oracle address register

The relabeling transports the prover, the function and the final
predicate. It has no restriction on the support of queries or the
dependence of the measured output on the table.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.InputEquiv

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X D Y W : Type} (e : X ≃ D)

def move (ψ : QState (X × Y × W)) : QState (D × Y × W) :=
  fun a => ψ (e.symm a.1,a.2)

theorem cancel (ψ : QState (X × Y × W)) : move e.symm (move e ψ) = ψ := by
  funext ⟨x,y,w⟩
  exact congrArg (fun k => ψ (k,y,w)) (e.symm_apply_apply x)

def step (U : QState (X × Y × W) → QState (X × Y × W))
    (ψ : QState (D × Y × W)) := move e (U (move e.symm ψ))

theorem step_move (U : QState (X × Y × W) → QState (X × Y × W)) (ψ : QState (X × Y × W)) :
    step e U (move e ψ) = move e (U ψ) := by rw [step,cancel]

theorem call (op : Y → Equiv.Perm Y) (H : D → Y) (ψ : QState (X × Y × W)) :
    permUnitary (stdOraclePerm op H) (move e ψ) =
      move e (permUnitary (stdOraclePerm op (H ∘ e)) ψ) := by
  funext ⟨x,y,w⟩
  change ψ (e.symm x,(op (H x)).symm y,w) =
    ψ (e.symm x,(op (H (e (e.symm x)))).symm y,w)
  rw [e.apply_symm_apply]

variable [Fintype X] [Fintype D] [Fintype Y] [Fintype W]

theorem norm_eq (ψ : QState (X × Y × W)) : sqNorm (move e ψ) = sqNorm ψ :=
  Equiv.sum_comp (Equiv.prodCongr e.symm (Equiv.refl _)) (fun a => ‖ψ a‖ ^ 2)

theorem unitary {U : QState (X × Y × W) → QState (X × Y × W)} (h : IsUnitary U) :
    IsUnitary (step e U) where
  map_add ψ φ := by
    funext s
    exact congrFun (h.map_add (move e.symm ψ) (move e.symm φ)) (e.symm s.1,s.2)
  map_smul c ψ := by
    funext s
    exact congrFun (h.map_smul c (move e.symm ψ)) (e.symm s.1,s.2)
  preserve_sqNorm ψ := by rw [step,norm_eq,h.preserve_sqNorm,norm_eq]

theorem measure (ψ : QState (X × Y × W)) (P : W → Prop) :
    measProb (fun v => P v.2.2) (move e ψ) = measProb (fun v => P v.2.2) ψ := by
  have proj_eq : proj (fun v => P v.2.2) (move e ψ) =
      move e (proj (fun v => P v.2.2) ψ) := rfl
  rw [measProb,proj_eq,norm_eq]
  rfl

variable (A : Prover X Y W) (op : Y → Equiv.Perm Y)

def simulator : Prover D Y W where
  init := move e A.init
  norm := (norm_eq e A.init).trans A.norm
  step j := step e (A.step j)
  unitary j := unitary e (A.unitary j)

theorem run (H : D → Y) (Q : ℕ) :
    runWithOracle H (simulator e A).step (permOracleV op) (simulator e A).init Q =
    move e (runWithOracle (H ∘ e) A.step (permOracleV op) A.init Q) := by
  induction Q with
  | zero => rfl
  | succ j ih =>
    change permUnitary (stdOraclePerm op H)
      (step e (A.step j) (runWithOracle _ _ _ _ j)) = _
    rw [ih,step_move,call]
    rfl

theorem pointwise (Q : ℕ) (H : D → Y) (P : W → Prop) :
    measProb (fun v => P v.2.2) ((simulator e A).step Q
      (runWithOracle H (simulator e A).step (permOracleV op) (simulator e A).init Q)) =
    measProb (fun v => P v.2.2) (A.step Q
      (runWithOracle (H ∘ e) A.step (permOracleV op) A.init Q)) := by
  rw [run,show (simulator e A).step Q = step e (A.step Q) from rfl,step_move,measure]

variable [DecidableEq X] [DecidableEq D]

theorem probability_eq (Q : ℕ) (P : W → (X → Y) → Prop) :
    probability A op Q P =
      probability (simulator e A) op Q (fun w H => P w (H ∘ e)) := by
  let keys := Equiv.arrowCongr e.symm (Equiv.refl Y)
  unfold probability
  rw [← Fintype.card_congr keys]
  congr 1
  rw [← Equiv.sum_comp keys]
  exact Finset.sum_congr rfl fun H _ => (pointwise e A op Q H (fun w => P w (H ∘ e))).symm

end Cryptix.CertiAkita.Qrom.InputEquiv

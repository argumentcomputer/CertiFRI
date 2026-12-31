import CryptixProofs.CertiFRI.Qrom.StdEquiv
import CryptixProofs.CertiFRI.Theory.Oracle.Program

/-!
# Finite quantum observers for a classical view

For each classical output, including any observable metadata, the
observer can have its own auxiliary register state, query circuit,
response unitaries and measurement. The query register may start
entangled with the auxiliary register.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Observer

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical

structure Strategy (X W Y : Type*) [Fintype X] [Fintype W] where
  steps : ℕ → QState (X × W) → QState (X × W)
  response : X → Y → QState W → QState W
  finish : QState (X × W) → QState (X × W)
  event : X × W → Prop
  steps_unitary : ∀ i, IsUnitary (steps i)
  response_unitary : ∀ x y, IsUnitary (response x y)
  finish_unitary : IsUnitary finish

abbrev Aux (X W : Type*) [Fintype X] [Fintype W] :=
  {ψ : QState (X × W) // IsUnitState ψ}

variable {X W Y : Type*} [Fintype X] [Fintype W]
  (obs : Strategy X W Y) (ψ : Aux X W) (q : ℕ) (H : X → Y)

def accept : ℝ := measProb obs.event (obs.finish (runWithOracle H obs.steps obs.response ψ.val q))

def query (s : QState (X × W)) : QState (X × W) :=
  fun p => obs.response p.1 (H p.1) (fun w => s (p.1,w)) p.2

theorem query_unitary : IsUnitary (query obs H) where
  map_add a b := by
    funext ⟨x,w⟩
    exact congrFun ((obs.response_unitary x (H x)).map_add
      (fun w => a (x,w)) (fun w => b (x,w))) w
  map_smul c a := by
    funext ⟨x,w⟩
    exact congrFun ((obs.response_unitary x (H x)).map_smul c (fun w => a (x,w))) w
  preserve_sqNorm a := by
    simp only [sqNorm,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ =>
      (obs.response_unitary x (H x)).preserve_sqNorm (fun w => a (x,w))

theorem run_unitary :
    IsUnitary (fun s => runWithOracle H obs.steps obs.response s q) := by
  induction q with
  | zero => exact IsUnitary.id
  | succ i ih => exact (query_unitary obs H).comp ((obs.steps_unitary i).comp ih)

theorem accept_bounds : 0 ≤ accept obs ψ q H ∧ accept obs ψ q H ≤ 1 :=
  ⟨measProb_nonneg _ _,measProb_le_one _ ((obs.finish_unitary.comp
    (run_unitary obs q H)).preserve_unit ψ.property)⟩

end Cryptix.CertiAkita.BlindedHop.Observer

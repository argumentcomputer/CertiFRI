import CryptixProofs.CertiAkita.DirectPairMaskToggle
import CryptixProofs.CertiAkita.DirectPairOracleTape

/-!
# Clean selector scratch through the entire second tape

Ordinary gates and the joint oracle act independently at each scratch
value. A flag instruction runs the concrete comparison program on the
expanded register. The comparison restores blank scratch even in a
superposition. Consequently a single scratch register suffices for the
entire preparation and is clear at every instruction boundary.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open Cryptix.CertiFRI.Qrom
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy)
open scoped Classical

variable {n : ℕ} {W : Type} {mask : Space → Prop}

def idleScratch (n : ℕ) (U : QState (Port W) → QState (Port W))
    (ψ : QState (Expanded n W)) : QState (Expanded n W) :=
  fun x => U (fun v => ψ (v,x.2)) x.1

variable [Fintype W]

theorem idleScratch_unitary {U : QState (Port W) → QState (Port W)} (h : IsUnitary U) :
    IsUnitary (idleScratch n U) where
  map_add ψ φ := by
    funext ⟨v,w⟩
    exact congrFun (h.map_add (fun t => ψ (t,w)) (fun t => φ (t,w))) v
  map_smul a ψ := by
    funext ⟨v,w⟩
    exact congrFun (h.map_smul a (fun t => ψ (t,w))) v
  preserve_sqNorm ψ := by
    conv => lhs; rw [sqNorm,Fintype.sum_prod_type_right]
    conv => rhs; rw [sqNorm,Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun w _ => h.preserve_sqNorm (fun v => ψ (v,w))

theorem idleScratch_eq {U : QState (Port W) → QState (Port W)} (h : IsUnitary U)
    (ψ : QState (Port W)) : idleScratch n U (cleared n ψ) = cleared n (U ψ) := by
  funext ⟨v,w⟩
  by_cases clear : w = (fun _ => false)
  · simp only [idleScratch,cleared,ite_eq_left clear]
  · have vanish : (fun t => cleared n ψ (t,w)) = 0 := by
      funext t
      simp only [cleared,ite_eq_right clear,Pi.zero_apply]
    change U (fun t => cleared n ψ (t,w)) v = if w = (fun _ => false) then U ψ v else 0
    rw [vanish,h.map_zero,ite_eq_right clear]
    rfl

namespace Selector.Implementation

variable {s : Selector mask} (c : s.Implementation) (H J : Hash)

def instruction : Instruction W → QState (Expanded s.scratch W) → QState (Expanded s.scratch W)
  | .flag => permUnitary (Mask.Program.switch c.program)
  | .gate g => idleScratch s.scratch g.run
  | .query => idleScratch s.scratch (permUnitary (stdOraclePerm Qrom.xor (joint H J)))

def execute : List (Instruction W) → QState (Expanded s.scratch W) → QState (Expanded s.scratch W)
  | [] => id
  | op :: rest => fun ψ => execute rest (c.instruction H J op ψ)

theorem instruction_unitary (op : Instruction W) : IsUnitary (c.instruction H J op) := by
  cases op with
  | flag => exact Mask.Program.unitary _
  | gate g => exact idleScratch_unitary g.unitary
  | query => exact idleScratch_unitary (isUnitary_permUnitary _)

theorem execute_unitary (ops : List (Instruction W)) : IsUnitary (c.execute H J ops) := by
  induction ops with
  | nil => exact IsUnitary.id
  | cons op rest ih => exact ih.comp (c.instruction_unitary H J op)

theorem instruction_eq (op : Instruction W) (ψ : QState (Port W)) :
    c.instruction H J op (cleared s.scratch ψ) =
      cleared s.scratch (perform s.flag H J op ψ) := by
  cases op with
  | flag => exact c.toggle_eq ψ
  | gate g => exact idleScratch_eq g.unitary ψ
  | query => exact idleScratch_eq (isUnitary_permUnitary _) ψ

theorem execute_eq (ops : List (Instruction W)) (ψ : QState (Port W)) :
    c.execute H J ops (cleared s.scratch ψ) =
      cleared s.scratch (dispatch s.flag H J ops ψ) := by
  induction ops generalizing ψ with
  | nil => rfl
  | cons op rest ih => simp only [execute,c.instruction_eq,ih,dispatch]

theorem second_eq (C : Strategy W) (H J : Hash) :
    c.execute H J (lower true C.tape) (cleared s.scratch (prepare C)) =
      cleared s.scratch (Pair.clean
        (ExtractRegistry.state C.prover C.calls (OracleSplit.join mask J H))) := by
  rw [c.execute_eq,← secondRun_eq s C H J]
  rfl

end Selector.Implementation
end Cryptix.CertiAkita.Direct.Product.Physical.Pair

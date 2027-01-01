import CryptixProofs.CertiAkita.DirectPairMaskSelectors
import CryptixProofs.CertiAkita.DirectPairOraclePort

/-!
# Coherent implementation of the selector instruction

The circuit permutes the supplied control and scratch registers for
every address. The comparison leaves the address, answer and prover
work untouched. On a state with clear scratch it acts exactly as the
oracle switch, including when addresses are in superposition.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open Cryptix.CertiFRI.Qrom
open LinkDigest (Space)
open Meter (Word)
open ExtractMeter (encode)
open scoped Classical

abbrev Expanded (n : ℕ) (W : Type) := Port W × Word n

variable {n : ℕ} {W : Type} {mask : Space → Prop}

def cleared (n : ℕ) (ψ : QState (Port W)) : QState (Expanded n W) :=
  fun x => if x.2 = (fun _ => false) then ψ x.1 else 0

namespace Mask.Program

def drive (p : Program n) (x : Expanded n W) : Expanded n W :=
  let result := run p (encode x.1.1.2) (x.1.1.1,x.2)
  (((result.1,x.1.1.2),x.1.2),result.2)

theorem drive_twice (p : Program n) : Function.Involutive (drive (W:=W) p) := by
  rintro ⟨⟨⟨b,z⟩,w⟩,s⟩
  simp only [drive,run_eq]
  simp

def switch (p : Program n) : Equiv.Perm (Expanded n W) :=
  ⟨drive p,drive p,drive_twice p,drive_twice p⟩

theorem preserve (p : Program n) (x : Expanded n W) :
    ((switch p).symm x).2 = x.2 := by
  change (drive p x).2 = _
  simp only [drive,run_eq]

theorem unitary [Fintype W] (p : Program n) :
    IsUnitary (permUnitary (switch (W:=W) p)) :=
  isUnitary_permUnitary _

end Mask.Program

namespace Selector.Implementation

variable {s : Selector mask}

theorem drive_clean (c : s.Implementation) (v : Port W) :
    (Mask.Program.switch c.program).symm (v,fun _ => false) =
      ((toggle s.flag).symm v,fun _ => false) := by
  change Mask.Program.drive c.program (v,fun _ => false) = _
  simp only [Mask.Program.drive,c.clean]
  rfl

theorem toggle_eq (c : s.Implementation) (ψ : QState (Port W)) :
    permUnitary (Mask.Program.switch c.program) (cleared s.scratch ψ) =
      cleared s.scratch (permUnitary (toggle s.flag) ψ) := by
  funext x
  by_cases clear : x.2 = (fun _ => false)
  · rcases x with ⟨v,t⟩
    change t = _ at clear
    subst t
    simp only [permUnitary,cleared,c.drive_clean,ite_true]
  · simp only [permUnitary,cleared,Mask.Program.preserve,ite_eq_right clear]

end Selector.Implementation
end Cryptix.CertiAkita.Direct.Product.Physical.Pair

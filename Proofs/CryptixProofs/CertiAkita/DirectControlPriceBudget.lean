import CryptixProofs.CertiAkita.DirectControlPriceTape

/-!
# Serial initialization, memory and readout costs

The work register retains the complete previous basis label and
the next work word. Both the ordinary circuit format and an
externally chosen key port pay for that register. The upper
budget charges all controlled branches and up to one swap per
basis value at the change of layout.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Serial

open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost bits)
open LinkDigest (Space)
open ExtractMeter (Reg Strategy)
open scoped Classical

theorem pair_bits (X Y : Type) [Fintype X] [Fintype Y] :
    bits (X × Y) ≤ bits X + bits Y := by
  apply Nat.clog_le_of_le_pow
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul (Meter.enough X) (Meter.enough Y)

def savedWidth (U V : Type) [Fintype U] [Fintype V] :=
  bits Space + bits Digest64 + bits U + bits V

theorem work_bits (U V : Type) [Fintype U] [Fintype V] :
    bits (Work U V) ≤ savedWidth U V := by
  have lower := pair_bits Digest64 U
  have outer := pair_bits Space (Digest64 × U)
  refine (pair_bits (Reg U) V).trans (Nat.add_le_add ?_ le_rfl)
  exact outer.trans ((Nat.add_le_add_left lower _).trans_eq (Nat.add_assoc ..).symm)

variable {U V : Type} [Fintype U] [Fintype V] (A : Strategy U) (B : U → Strategy V) (q : ℕ)

def actual (key : ℕ) : Cost :=
  let mem := bits (Work U V)
  let width := key + bits Digest64 + mem
  let gates := Fintype.card (Reg V) * (A.tape.length - A.calls) +
    switchLength A B + ∑ i : Reg U, gatesThrough (B i.2.2) q
  ⟨width + (A.calls + q + gates) + mem,width,A.calls + q⟩

def budget (key : ℕ) : Cost :=
  let mem := savedWidth U V
  let width := key + bits Digest64 + mem
  ⟨width + (A.calls + q + gateBudget A B) + mem,width,A.calls + q⟩

theorem cost_eq : (serial A B q).cost = actual A B q (bits Space) := by
  rw [Circuit.cost,tape_exact]
  rfl

theorem port_eq {Z : Type} (fmt : Meter.Format Space Digest64 (Work U V) Z) :
    (serial A B q).portCost fmt = actual A B q fmt.keyWidth := by
  rw [Circuit.portCost,tape_exact]
  rfl

theorem actual_fits (key : ℕ) : (actual A B q key).Fits (budget A B q key) := by
  have mem := work_bits U V
  have wi := Nat.add_le_add_left mem (key + bits Digest64)
  have tape := tape_le A B q
  rw [tape_exact] at tape
  exact ⟨Nat.add_le_add (Nat.add_le_add wi tape) mem,wi,le_rfl⟩

theorem cost_fits : (serial A B q).cost.Fits (budget A B q (bits Space)) := by
  rw [cost_eq]
  exact actual_fits ..

theorem port_fits {Z : Type} (fmt : Meter.Format Space Digest64 (Work U V) Z) :
    ((serial A B q).portCost fmt).Fits (budget A B q fmt.keyWidth) := by
  rw [port_eq]
  exact actual_fits ..

theorem width_le (u : U) :
    (serial A B q).cost.width ≤ A.cost.width + (B u).cost.width := by
  refine (Nat.add_le_add_left (work_bits U V) (bits Space + bits Digest64)).trans_eq ?_
  change _ = (bits Space + bits Digest64 + bits U) + (bits Space + bits Digest64 + bits V)
  have regroup (p x y : ℕ) : p + (p+x+y) = (p+x)+(p+y) := by omega
  exact regroup (bits Space + bits Digest64) (bits U) (bits V)

theorem time_le :
    (serial A B q).cost.time ≤ A.cost.width + (B A.initial.2.2).cost.width +
      (A.calls+q+gateBudget A B) + savedWidth U V :=
  Nat.add_le_add (Nat.add_le_add (width_le A B q _) (tape_le A B q)) (work_bits U V)

end Cryptix.CertiAkita.Direct.Control.Serial

import CryptixProofs.CertiAkita.V7Port

/-!
# Metering both tags and auxiliary work wires

For j extra bits, the quantum address register, work register,
measurement, packet memory and recorded processor all pay their new
widths. Every one of the hundred reserved log entries contains the
complete tagged address. The timing formula includes the additional
copy and logging ticks at every possible call.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Port

open Meter Meter.Compile Meter.Compile.APQ2
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {Z : Type} [Fintype Z] {z : ℕ} (inner : Z ↪ Word z)

abbrev Strategy (Z : Type) [Fintype Z] (j : ℕ) :=
  Circuit (Family.Domain Public.Statement ⊕ Z) Digest64 (OutputWord j)

def cost (B : Processor) {j : ℕ} (A : Strategy Z j) : Cost :=
  ⟨A.tape.length + B.code.length + 2*B.width + 54948974 + 306*j,
    2*B.width + 16979928 + 103*j,A.calls + 100⟩

private theorem width_bound (j d : ℕ) :
    max (162333+j+512+(99999*9+j))
      (max (99999*9+j+(d+j))
        (2*(d+j)+(162333+j)+512+100*(162846+j)+532483)) =
          2*d+16979928+103*j := by omega

theorem account (p : Plan (format inner)) (B : Processor) (A : Strategy Z (z+1))
    (memory : p.width = B.width + (z+1)) (capacity : p.capacity = cap)
    (init : p.prepare.length = 18*cap) (ops : p.code.length = B.code.length) :
    (A.portCost (format inner)).seq (p.reserve 100) = cost B A := by
  obtain ⟨key,log,io,result⟩ := lengths inner
  simp only [Circuit.portCost,Plan.reserve,Plan.packetCost,Plan.processCost,Cost.seq,
    Matrix.answer_width,OutputWord,Matrix.word_width,log,io,result,
    memory,capacity,init,ops,cost,cap]
  rw [key]
  apply congrArg₂ (fun t w => Cost.mk t w (A.calls+100))
  · ring
  · exact width_bound (z+1) B.width

end Cryptix.CertiAkita.V7.Port

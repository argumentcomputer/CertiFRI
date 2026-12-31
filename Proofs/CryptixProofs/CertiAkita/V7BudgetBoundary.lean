import Cryptix.CertiAkita.V7Budget

/-!
# Integer boundary controls for the pinned v7 budget

The small systems here isolate the numerical checker. They are not
asserted to come from a key decoder. In particular, the empty case
checks that excessive exponents are never evaluated on that branch.
-/

namespace Cryptix.CertiAkita.V7.Budget

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

theorem cutoff (x : Nat) : fits x = true ↔ x ≤ 432345563724251136 := by
  have eq : 3 * Goldilocks.order^5 / (4 * 2^261) = 432345563724251136 := by decide +kernel
  rw [fits,decide_eq_true_eq,←eq,Nat.le_div_iff_mul_le (by decide +kernel : 0 < 4 * 2^261),
    Nat.mul_comm x]

namespace Controls

private def probe (active : Bool) (degree blowup : Nat) : System Goldilocks Digest64 :=
  ⟨if active then #[default] else #[],none,if active then #[none] else #[],
    ⟨blowup,8,4,187,0,28⟩,degree⟩

theorem exponent_edges :
    pointOk (probe true 0 55) = true ∧
    pointOk (probe true 0 56) = false ∧
    pointOk (probe true (2^60) 3) = false ∧
    pointOk (probe false (2^60) 3) = true := by decide +kernel

theorem batch_edges :
    let sys := probe true 29 3
    let limit := 432345563724251136
    let B : BatchBounds := ⟨1,1,0,0,0,0⟩
    check sys { B with rows := limit/45 } = true ∧
    check sys { B with rows := limit/45+1 } = false ∧
    check sys { B with messages := limit/2-1 } = true ∧
    check sys { B with messages := limit/2 } = false ∧
    check sys { B with len := limit/2 } = true ∧
    check sys { B with len := limit/2+1 } = false := by decide +kernel

end Controls
end Cryptix.CertiAkita.V7.Budget

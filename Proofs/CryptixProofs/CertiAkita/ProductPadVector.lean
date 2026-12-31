import CryptixProofs.CertiAkita.ProductPad
import CryptixProofs.CertiAkita.VectorSingle

/-!
# Pad indexed answers and group them into a vector at the same query count

Both simulations operate on the very same Q calls. The event only
projects out the extra answer component and the ancillary registers.
-/

namespace Cryptix.CertiAkita.Qrom.ProductPad

variable {X Y Z W : Type} {k : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z] [Fintype W]

theorem vector_eq (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y)
    (padOp : Z → Equiv.Perm Z) (Q : ℕ) (P : W → (X → Fin k → Y) → Prop) :
    probability A op Q (fun w H => P w (Function.curry H)) =
      probability (VectorSingle.simulator (simulator (Z := Z) A))
        (VectorOracle.operation (operation op padOp)) Q
        (fun s H => P s.2.2 (fun x i => (H x i).1)) :=
  (probability_eq A op padOp Q (fun w H => P w (Function.curry H))).trans
    (VectorSingle.probability_eq (simulator A) (operation op padOp) Q
      (fun w H => P w (fun x i => (H x i).1)))

omit [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z] in
theorem vector_blank (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
    (y₀ : Y) (z₀ : Z) (hop : ∀ y, op y y₀ = y) (hpad : ∀ z, padOp z z₀ = z)
    (u : Fin k → Y × Z) : VectorOracle.operation (operation op padOp) u (fun _ => (y₀,z₀)) = u :=
  funext fun i => operation_blank op padOp y₀ z₀ hop hpad (u i)

end Cryptix.CertiAkita.Qrom.ProductPad

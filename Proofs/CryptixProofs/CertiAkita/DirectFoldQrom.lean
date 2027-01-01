import CryptixProofs.CertiAkita.DirectFoldObligations
import CryptixProofs.CertiAkita.DirectProductMeter

/-!
# The direct PCS boundary for a pinned native input

An unexplained continuation has no live array committing to the
supplied public root and opening at the arithmetic request. The
reduction uses the existing joint price once. No first successor
scalar is required by the new residual event. The final packed
evaluation and the two consistency tests are still obligations.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

variable {W : Type} (pin : Sequential.Public) (front : Front) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop)

variable {κ : Type} [ShellTape κ] in
def Unexplained (w : W) (H : Hash) :=
  Readout.continued pin front input later w H ∧ ¬∃ cells, Application front (input w) cells

open scoped NativeTape in
theorem native_event (w : W) :
    Unexplained pin front input later w blake ↔
    (pin.input = some (input w).x ∧ ∃ c, pin.native front (input w) = some c ∧ later w blake c) ∧
      ¬∃ cells, Application front (input w) cells := by
  rw [Unexplained,Readout.concrete_event]

variable {κ : Type} [ShellTape κ]

def Residual (B : Book) (cells : W → Hash → Array F) (w : W) (H : Hash) :=
  pin.input = some (input w).x ∧ ∃ r, Ran (pipeline front) (input w) H r ∧
    later w H r.output ∧ Gap front (input w) H r (cells w H) (firstArray B H r) (secondArray B H r)

theorem split {x : Input} (valid : pin.input = some x) (B : Book)
    (cells : W → Hash → Array F) (w : W) (H : Hash)
    (bad : Unexplained pin front input later w H) :
    Residual pin front input later B cells w H ∨ Lost x front B (input w) H := by
  obtain ⟨⟨fixed,c,hit,after⟩,no⟩ := bad
  obtain ⟨r,run,rfl⟩ := Sequential.ran_iff.mp hit
  by_cases lost : Lost x front B (input w) H
  · exact .inr lost
  have eq : (input w).x = x := Option.some.inj (fixed.symm.trans valid)
  refine .inl ⟨fixed,r,run,after,?_⟩
  by_contra clear
  have success := recovered (cells w H) run (by rwa [eq] : ¬Lost (input w).x front B (input w) H) clear
  exact no ⟨_,success.application⟩

theorem native_reduction [Fintype W] {x : Input} (valid : pin.input = some x)
    (B : Book) (cells : W → Hash → Array F) (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (Unexplained pin front input later) ≤
      probability A xor Q (Residual pin front input later B cells) + budget Q := by
  have step := Qrom.probability_split A xor Q _ _ _ (split pin front input later valid B cells)
  exact step.trans (add_le_add le_rfl (combined x front B input A Q))

end Cryptix.CertiAkita.Direct.Product.Fold

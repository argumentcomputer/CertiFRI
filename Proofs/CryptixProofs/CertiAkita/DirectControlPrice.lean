import CryptixProofs.CertiAkita.DirectControlPriceBudget

/-!
# Price of the concrete implementation of serial composition

The machine below uses the same initial label, layout switch and
readout as the serial law. Keeping the witness explicit connects
the cost to the strategy realizing that law. The gate count is in
the addressed two-level gate model and retains each replication
factor from the complete control register.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Serial

open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost bits)
open LinkDigest (Space)
open ExtractMeter (Reg Strategy)
open scoped Classical

variable {I α β : Type} {n m : ℕ} (A : Machine I α n) (B : Machine (I × α) β m)

def nextCircuit (i : I) (w : A.mem) := B.circuit (i,A.read i w)

theorem next_calls (i : I) (w : A.mem) : (nextCircuit A B i w).calls = m :=
  B.calls _

def composed : Machine I β (n+m) where
  mem := Work A.mem B.mem
  finite := inferInstance
  circuit i := serial (A.circuit i) (nextCircuit A B i) m
  calls i := congrArg (· + m) (A.calls i)
  read i z := B.read (i,A.read i z.1.2.2) z.2

theorem composed_law : (composed A B).law = thenLaw A.law B.law := by
  funext i H f
  exact expectation (A.circuit i) (nextCircuit A B i) m H (next_calls A B i)
    (fun u v => f (B.read (i,A.read i u) v))

theorem composed_length (i : I) :
    ((composed A B).circuit i).tape.length =
      n + m + (Fintype.card (Reg B.mem) * ((A.circuit i).tape.length - n) +
        switchLength (A.circuit i) (nextCircuit A B i) +
        Fintype.card Space * Fintype.card Digest64 *
          ∑ u, ((B.circuit (i,A.read i u)).tape.length - m)) := by
  have h := tape_length (A.circuit i) (nextCircuit A B i) m (next_calls A B i)
  rw [A.calls i] at h
  exact h

theorem composed_cost (i : I) :
    ((composed A B).circuit i).cost =
      actual (A.circuit i) (nextCircuit A B i) m (bits Space) :=
  cost_eq ..

theorem composed_fits (i : I) :
    ((composed A B).circuit i).cost.Fits
      (budget (A.circuit i) (nextCircuit A B i) m (bits Space)) :=
  cost_fits ..

theorem composed_width (i : I) (u : A.mem) :
    ((composed A B).circuit i).cost.width ≤
      (A.circuit i).cost.width + (B.circuit (i,A.read i u)).cost.width :=
  width_le (A.circuit i) (nextCircuit A B i) m u

theorem priced {P : Law I α} {T : Law (I × α) β} (p : Can n P) (t : Can m T) :
    ∃ (left : Machine I α n) (right : Machine (I × α) β m),
      left.law = P ∧ right.law = T ∧
      (composed left right).law = thenLaw P T ∧
      ∀ i, ((composed left right).circuit i).cost.Fits
        (budget (left.circuit i) (nextCircuit left right i) m (bits Space)) := by
  obtain ⟨left,rfl⟩ := p
  obtain ⟨right,rfl⟩ := t
  exact ⟨left,right,rfl,rfl,composed_law left right,composed_fits left right⟩

end Cryptix.CertiAkita.Direct.Control.Serial

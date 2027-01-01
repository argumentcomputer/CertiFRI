import CryptixProofs.CertiAkita.DirectControlPriceBlocks

/-!
# Length of the actual serial tape

Each input tape consists of one call per oracle round and the
surrounding gate blocks. The serial circuit uses shared oracle
calls, but its controlled gate lists contain all control slices.
The prefix formula also applies when the right input has fewer
or more calls than the prescribed schedule.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Serial

open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost bits)
open LinkDigest (Space)
open ExtractMeter (Reg Strategy)
open scoped Classical

def gatesThrough {W : Type} (A : Strategy W) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), (A.block k).length

theorem gates_last {W : Type} (A : Strategy W) :
    gatesThrough A A.calls = A.tape.length - A.calls := by
  rw [Circuit.tape_length,Nat.add_sub_cancel_left]
  rfl

theorem gates_full {W : Type} (A : Strategy W) {n : ℕ} (fit : A.calls ≤ n) :
    gatesThrough A n = A.tape.length - A.calls := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le fit
  have empty (j : ℕ) : A.block (A.calls+1+j) = [] := by
    rw [Circuit.block,dite_eq_right (by omega)]
  rw [← gates_last,gatesThrough,gatesThrough,show n+1 = A.calls+1+k by omega,
    Finset.sum_range_add]
  simp only [empty,List.length_nil,Finset.sum_const_zero,Nat.add_zero]

theorem gates_le {W : Type} (A : Strategy W) (n : ℕ) :
    gatesThrough A n ≤ A.tape.length - A.calls := by
  rcases Nat.le_total n A.calls with short|long
  · rw [← gates_last]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ short))
      (fun _ _ _ => Nat.zero_le _)
  · exact (gates_full A long).le

variable {U V : Type} [Fintype U] [Fintype V] (A : Strategy U) (B : U → Strategy V) (q : ℕ)

theorem tape_exact :
    (serial A B q).tape.length =
      A.calls + q + (Fintype.card (Reg V) * (A.tape.length - A.calls) +
        switchLength A B + ∑ i : Reg U, gatesThrough (B i.2.2) q) := by
  rw [Circuit.tape_length,show (serial A B q).calls = A.calls + q from rfl,
    block_total,← Finset.mul_sum,← gates_last]
  unfold gatesThrough
  rw [Finset.sum_comm (s := Finset.range (q+1))]

theorem control_sum (f : U → ℕ) :
    (∑ i : Reg U, f i.2.2) =
      Fintype.card Space * Fintype.card Digest64 * ∑ u, f u := by
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_assoc]

theorem tape_length (calls : ∀ u, (B u).calls = q) :
    (serial A B q).tape.length =
      A.calls + q + (Fintype.card (Reg V) * (A.tape.length - A.calls) +
        switchLength A B + Fintype.card Space * Fintype.card Digest64 *
          ∑ u, ((B u).tape.length - q)) := by
  have full (u : U) : gatesThrough (B u) q = (B u).tape.length - q :=
    (gates_full (B u) (calls u).le).trans (by rw [calls])
  rw [tape_exact,control_sum (fun u => gatesThrough (B u) q)]
  simp only [full]

def gateBudget :=
  Fintype.card (Reg V) * (A.tape.length - A.calls) +
    Fintype.card (Reg V) * Fintype.card (Reg U) +
      ∑ i : Reg U, ((B i.2.2).tape.length - (B i.2.2).calls)

theorem tape_le : (serial A B q).tape.length ≤ A.calls + q + gateBudget A B := by
  rw [tape_exact,gateBudget]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add le_rfl (switch_le A B))
    (Finset.sum_le_sum fun i _ => gates_le (B i.2.2) q)) _

theorem uniform_bound {left right : ℕ}
    (a : A.tape.length ≤ left) (b : ∀ u, (B u).tape.length ≤ right) :
    (serial A B q).tape.length ≤
      A.calls + q + (Fintype.card (Reg V) * (left - A.calls) +
        Fintype.card (Reg V) * Fintype.card (Reg U) + Fintype.card (Reg U) * right) := by
  refine (tape_le A B q).trans (Nat.add_le_add_left ?_ _)
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right a _)) le_rfl
  · have le : (∑ i : Reg U, ((B i.2.2).tape.length - (B i.2.2).calls)) ≤
        ∑ _ : Reg U, right :=
      Finset.sum_le_sum fun i _ => (Nat.sub_le ..).trans (b i.2.2)
    rwa [Finset.sum_const,Finset.card_univ,smul_eq_mul] at le

end Cryptix.CertiAkita.Direct.Control.Serial

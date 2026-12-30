import Cryptix.CertiAkita.ColumnBatch
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Independent column draws as a finite oracle answer

The original column check evaluates at independent coordinates. Transfer
its executable list-count bound to a uniform vector by injecting each bad
vector into the filtered enumeration of all challenge lists.
-/

namespace Cryptix.CertiAkita.ColumnBatch

open Cryptix.CertiFRI.Oracle

variable {q : ℕ} [NeZero q]

/-- Some fixed column target is wrong, but the single packed scalar agrees. -/
def uniformHit (z : List (Fin q)) (n : ℕ) (table v : ℕ → Fin q) (r : Fin n → Fin q) : Prop :=
  (∃ j < 2^n, targets z table j ≠ v j) ∧
    mle (z ++ List.ofFn r) table = expected (List.ofFn r) v

/-- Uniform independent coordinates give the original `n / q` error term.
This counts joint oracle answers before applying the quantum query bound. -/
theorem uniformHit_rate (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    (z : List (Fin q)) (n : ℕ) (table v : ℕ → Fin q) :
    FractionLE (uniformHit z n table v) ((n : ℝ) / q) := by
  classical
  by_cases wrong : ∃ j < 2^n, targets z table j ≠ v j
  · obtain ⟨j, hj, hne⟩ := wrong
    have bound := false_target_bound field z n table v j hj hne
    let test := fun s : List (Fin q) => mle (z ++ s) table == expected s v
    have hc : (Finset.univ.filter (uniformHit z n table v)).card ≤
        (draws q n).countP test := by
      rw [List.countP_eq_length_filter]
      refine le_trans ?_ (List.toFinset_card_le _)
      refine Finset.card_le_card_of_injOn List.ofFn ?_ List.ofFn_injective.injOn
      intro r hr
      have hit := (Finset.mem_filter.mp hr).2
      refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr hit.2⟩)
      have hc := draws_count (List.ofFn r)
      rw [List.length_ofFn] at hc
      exact List.count_pos_iff.mp (by omega)
    have h := (Nat.mul_le_mul_left q hc).trans bound
    rw [draws_length] at h
    rw [fractionLE_iff_card_filter, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q)), mul_comm]
    exact_mod_cast h
  · exact (FractionLE.false.mono_left (fun _ h => wrong h.1)).mono_right (by positivity)

end Cryptix.CertiAkita.ColumnBatch

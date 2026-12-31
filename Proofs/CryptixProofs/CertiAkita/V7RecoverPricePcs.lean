import CryptixProofs.CertiAkita.V7RecoverPrice
import CryptixProofs.CertiAkita.V7MainPriceLive

/-!
# Numerical allowances for the physical tensor and fold turns

Price one 32-coordinate tensor turn and 32 individual fold turns.
The arithmetic includes the price of the path to each challenge.
It supplies no event reduction or probability claim about the PCS
checks. Those require their own verifier and oracle arguments.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverPrice

open Cryptix.CertiFRI.P3
open Qrom.Chain (price)
open WireHash (share)

set_option exponentiation.threshold 1024

variable (s : Schedule)

def foldRate := ((s.physicalPrice : ℝ) + 20) * 2^s.height / Fintype.card Fp5Model

def tensorRate := 32 * (((s.physicalPrice : ℝ) + 20) * 2^s.height) / Fintype.card Fp5Model

theorem fold_nonneg : 0 ≤ foldRate s := by unfold foldRate;positivity

theorem tensor_nonneg : 0 ≤ tensorRate s := by unfold tensorRate;positivity

theorem tensor_eq : tensorRate s = 32 * foldRate s := by rw [tensorRate,foldRate,mul_div_assoc]

theorem coefficient :
    32 * (8 * 2^256 * foldRate s + 1/2^187) ≤ 83/256 := by
  rw [foldRate,Fp5Model.card_fp5Model]
  cases s <;> norm_num [Schedule.physicalPrice,Schedule.height,Goldilocks.order]

variable {Q N : ℕ}

/-- Any one path with the full tensor rate fits this allowance. -/
theorem tensor_any {V : ℕ} (depth : V ≤ 100) (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    price Q V (tensorRate s) ≤ 83/256 * share N := by
  refine (path (tensor_nonneg s) depth cost cap).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [tensor_eq]
  linarith only [coefficient s]

/-- The initial path includes the five field turns and the sixth
absorption, followed by the counter row. -/
theorem tensor_price (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    price Q 7 (tensorRate s) ≤ 83/256 * share N :=
  tensor_any s (by decide) cost cap

theorem fold_any {V : ℕ} (depth : V ≤ 100) (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    price Q V (foldRate s) ≤ 83/256/32 * share N := by
  refine (path (fold_nonneg s) depth cost cap).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [coefficient s]

theorem fold_sum (length : Fin 32 → ℕ) (depth : ∀ i, length i ≤ 100)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    (∑ i : Fin 32, price Q (length i) (foldRate s)) ≤ 83/256 * share N := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => fold_any s (depth i) cost cap
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

theorem fold_price (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    (∑ i : Fin 32, price Q (7+i.val+1) (foldRate s)) ≤ 83/256 * share N :=
  fold_sum s (fun i => 7+i.val+1) (fun i => by omega) cost cap

def priced (Q : ℕ) :=
  price Q 7 (tensorRate s) +
    (∑ i : Fin 32, price Q (7+i.val+1) (foldRate s)) +
    ∑ k : Fin 33, price Q (7+k.val+1) Schedule.terminalRate

theorem combined (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    priced s Q ≤ 179/256 * share N :=
  (add_le_add (add_le_add (tensor_price s cost cap) (fold_price s cost cap))
    (depths cost cap)).trans_eq (by ring)

variable {sys : System5}

/-- The remaining physical share for a checked dynamic key after
deducting all the nominal prices, before any row-authentication proof. -/
theorem dynamic_room (checked : MainPrice.check sys = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    (14/256 - 1220609/2^40) * share N ≤
      MainPrice.remaining sys Index.dynamicBounds Q N - priced (Profile.schedule sys) Q := by
  linarith only [MainPrice.dynamic_room checked cost cap,
    combined (Profile.schedule sys) cost cap]

theorem dynamic_budget (checked : MainPrice.check sys = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    MainPrice.total sys Index.dynamicBounds Q +
      (priced (Profile.schedule sys) Q + 13/256 * share N) ≤ 193/256 * share N := by
  apply MainPrice.allocate
  have room := dynamic_room checked cost cap
  have simple : 13/256 * share N ≤ (14/256 - 1220609/2^40) * share N :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith only [room,simple]

end Cryptix.CertiAkita.V7.RecoverPrice

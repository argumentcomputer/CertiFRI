import CryptixProofs.CertiAkita.WideChallenge
import CryptixProofs.CertiAkita.WeightedRecorderGame

/-!
# Quantum budget of the wide AIR lookup challenge pair

Both counter expansion and the compression collision term use the
same WHIR address space. This price covers a three-query final
recorder. Later proof stages need a joint recorder and their own
terms. No public schedule or computational assumption is inferred
from this information bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideBalance

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom
open BlindedHop.Weighted
open scoped Classical

set_option exponentiation.threshold 512

def charge (n : ℕ) : ℝ :=
  (65/64) * 8 * (n:ℝ)^2 * (1/2^277) + 65 * 180 * (n:ℝ)^3 / Fintype.card Digest64

def budget (n : ℕ) : ℝ := (1/65536) * ((n:ℝ) / 2^128)^2

theorem fits (q : ℕ) (small : q+3 ≤ 2^64) :
    charge (q+3) + 2 * (3:ℝ) / Fintype.card WhirQromY ≤ budget (q+3) := by
  have hc : (2:ℝ)^512 ≤ (Fintype.card WhirQromY : ℝ) := by
    have h : (2:ℕ)^512 ≤ Fintype.card WhirQromY := by
      rw [card_whirQromY, show (2:ℕ)^512 = (2^128)^4 by rw [← pow_mul]]
      exact le_self_pow₀ (by decide) (by decide)
    exact_mod_cast h
  have x : (1:ℝ) ≤ ((q+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ q+3)
  have y : ((q+3:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast small
  have lo := one_le_pow₀ x (n := 2)
  have hi := mul_le_mul_of_nonneg_left y (sq_nonneg ((q+3:ℕ):ℝ))
  unfold charge budget
  rw [card_digest64,Nat.cast_pow,Nat.cast_ofNat,pow_succ ((q+3:ℕ):ℝ) 2,div_pow]
  refine le_trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by norm_num)) (by positivity)))
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc)) ?_
  generalize ((q+3:ℕ):ℝ)^2 = a at lo ⊢
  norm_num
  linarith

variable {W : Type*} [Fintype W] (p : Policy) (comp : Adv W → WhirComp Unit)
    {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (q nv : ℕ)

theorem trouble_le :
    measProb (fun st => Trouble (mark p) st.2) (experiment comp hAdvU hψ q nv) ≤
      charge (q+nv) := by
  unfold experiment
  rw [Cryptix.CertiWHIR.Qrom.measProb_db_liftAdv (isUnitary_verFinalOfComp whirX0 nv)
    (Trouble (mark p))]
  exact progress (stable p) (by positivity : (0:ℝ) ≤ 1/2^277) (rate p)
    (isUnitary_permOracleV whirOpY)
    (verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ q nv)
    (fun _ => rfl) (q+nv)

/-- The event may depend on all measured side information. -/
theorem outcome_le (E : Outcome W nv → Prop) [DecidablePred E]
    (cost : ∀ a, (comp a).QueryBound nv)
    (bad : ∀ st, E st → Trouble (mark p) st.2 ∨ Missing comp nv st) :
    measProb E (experiment comp hAdvU hψ q nv) ≤
      charge (q+nv) + 2 * (nv:ℝ) / Fintype.card WhirQromY :=
  (measProb_le_add_of_imp bad _).trans
    (add_le_add (trouble_le p comp hAdvU hψ q nv) (recording_error comp hAdvU hψ q nv cost))

end Cryptix.CertiAkita.WideBalance

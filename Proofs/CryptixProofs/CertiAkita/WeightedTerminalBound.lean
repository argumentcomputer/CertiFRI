import CryptixProofs.CertiAkita.WeightedTerminalStable
import CryptixProofs.CertiAkita.WeightedRecorderBound

/-!
# Terminal-only database bound

Each of the eight absorption indices is fixed by the key. A test uses
the rate for one fresh XOF buffer. The progress theorem includes
collisions and the effect of insertions on the earlier reads, and
requires stability of the round-one entry rule. The bound here is on
database evidence. It does not assume the initial state can already
be recovered in every accepting execution.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Terminal

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom

open scoped Classical

set_option exponentiation.threshold 512 in
theorem terminal_budget (N : ℕ) (cap : N ≤ 2^128) :
    (65/64 : ℝ) * 8 * (N:ℝ)^2 * (1/2^318) +
      65 * 180 * (N:ℝ)^3 / Fintype.card Digest64 ≤
      ((N:ℝ)/2^128)^2 / 2^58 := by
  have le : (N:ℝ) ≤ 2^128 := by exact_mod_cast cap
  have nn := sq_nonneg (N:ℝ)
  have cubic : (N:ℝ)^3 ≤ (N:ℝ)^2 * 2^128 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left le nn
  rw [card_digest64,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  generalize (N:ℝ)^2 = x at nn cubic ⊢
  generalize (N:ℝ)^3 = y at cubic ⊢
  norm_num at cubic ⊢
  linarith

variable {W : Type*} [Fintype W] (seed : Entry.Seed) (law : Entry.Lawful seed)
  (comp : Adv W → WhirComp Unit)
  {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ)

include law

theorem database_bound (cap : Q+Nv ≤ 2^128) :
    measProb (fun s => Trouble (mark (Entry.terminal seed)) s.2)
      (experiment comp hAdvU hψ Q Nv) ≤ (((Q+Nv:ℕ):ℝ) / 2^128)^2 / 2^58 := by
  unfold experiment
  rw [Cryptix.CertiWHIR.Qrom.measProb_db_liftAdv (isUnitary_verFinalOfComp whirX0 Nv)
    (Trouble (mark (Entry.terminal seed)))]
  exact (progress (stable_terminal seed law) (by positivity : (0:ℝ) ≤ 1/2^318)
    (mark_rate (Entry.terminal seed)) (isUnitary_permOracleV whirOpY)
    (verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ Q Nv)
    (fun _ => rfl) (Q+Nv)).trans (terminal_budget (Q+Nv) cap)

theorem database_bound_64 (cap : Q+Nv ≤ 2^64) :
    measProb (fun s => Trouble (mark (Entry.terminal seed)) s.2)
      (experiment comp hAdvU hψ Q Nv) ≤ 1/(2:ℝ)^186 := by
  have low : ((Q+Nv:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast cap
  refine (database_bound seed law comp hAdvU hψ Q Nv (cap.trans (by decide))).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 2^58 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.BlindedHop.Weighted.Terminal

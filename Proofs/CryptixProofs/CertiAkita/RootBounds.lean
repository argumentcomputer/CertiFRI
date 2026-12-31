import CryptixProofs.CertiAkita.RootEvents
import CryptixProofs.CertiAkita.JointBounds

/-!
# Quantum bounds for the public root certificate

Condition on the whole prefix oracle. The measured prover output can
select an arbitrary frame. The added oracle is independently indexed by
the full root request and slot. The first result concerns weak opening
existence. The second concerns the executable recovery algorithm.
-/

noncomputable section

namespace Cryptix.CertiAkita.RootBatch

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical
set_option exponentiation.threshold 512

/-- Number of slots sufficient for recovery. The union bound includes
all coordinates and all orientations of their sign-flip pairs. -/
def recoverySlots {q : ℕ} (p : Params q) := 264 + p.vars + 4^p.count / 2

private theorem ratio (a b k : ℕ) (h : 264+a+b ≤ k) :
    (2:ℝ)^a * 2^b / 2^k ≤ 1 / 2^264 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {q : ℕ} [NeZero q] (p : Params q)

theorem miss_rate_264 (width : p.count ≤ 256) (k : ℕ) (hk : recoverySlots p ≤ k) :
    FractionLE (fun ys : Fin k → TerminalBatch.Word =>
      ¬ Covered p (fun i => challenge p (ys i))) (1 / 2^264) := by
  refine (coverage_rate p width k).mono_right ?_
  rw [show p.count = 2^p.vars from rfl,Nat.cast_pow,Nat.cast_ofNat]
  exact ratio _ _ _ hk

private theorem arithmetic (Q : ℕ) (M : ℝ) (large : 2^512 ≤ M) :
    16 * ((2*Q+2 : ℕ) : ℝ)^2 * (1/2^264) + 2 / M ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 := by
  let n := ((Q+1 : ℕ) : ℝ)
  have one : 1 ≤ n := by unfold n; exact_mod_cast Nat.succ_pos Q
  have sq : 1 ≤ n^2 := one_le_pow₀ one
  have eq : ((2*Q+2 : ℕ) : ℝ) = 2*n := by unfold n; push_cast; ring
  rw [eq]
  calc
    _ ≤ 16*(2*n)^2 * (1/2^264) + 2/2^512 * n^2 := by
      exact add_le_add le_rfl (le_trans (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) large) (le_mul_of_one_le_right (by positivity) sq))
    _ = (64*(1/2^264) + 2/2^512) * n^2 := by ring
    _ ≤ (1/(2^128)^2/2) * n^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg n)
    _ = (n/2^128)^2/2 := by ring

/-- Bound a single adaptive selection from k separately addressable
slots. The two-query simulation also preserves the final unitary. -/
private theorem indexed {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    (k : ℕ) (hk : 264 ≤ k) (A : Qrom.Prover (X × Fin k) TerminalBatch.Word W)
    (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word)
    (hop : ∀ u, op u (0,0) = u) (inv : ∀ u, Function.Involutive (op u))
    (x₀ : X) (Q : ℕ) (P : W → (X × Fin k → TerminalBatch.Word) → Prop)
    (select : W → X) (mark : X → (Fin k → TerminalBatch.Word) → Prop)
    (rate : ∀ x, FractionLE (mark x) (1/2^264))
    (hit : ∀ w H, P w H → mark (select w) (fun i => H (select w,i))) :
    Qrom.probability A op Q P ≤ (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 := by
  have bound := Qrom.vector_query_bound select mark rate (by positivity)
    A op x₀ (0,0) hop inv Q
  have card : (2 : ℝ)^512 ≤ Fintype.card (Fin k → TerminalBatch.Word) := by
    rw [Fintype.card_fun,Fintype.card_fin,OracleReplay.Tagged.word_card]
    exact_mod_cast (show (2:ℕ)^512 ≤ (2^512)^k by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)^512)
        (by omega : 1 ≤ k))
  refine le_trans ?_ (bound.trans (arithmetic Q _ card))
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  apply measProb_mono
  exact fun s => hit s.2.2 H

variable {σ : Type} (o : Oracle q σ) (cap k : ℕ) {W : Type} [Fintype W]
  (frame : W → Qrom.Frame q)
  (A : Qrom.Prover (Key p o.tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word)
  (hop : ∀ u, op u (0,0) = u) (inv : ∀ u, Function.Involutive (op u)) (Q : ℕ)

include hop inv

theorem missing_fixed (width : p.count ≤ 256) (hh : half q + half q = 1)
    (hk : 264 ≤ k) :
    Qrom.probability A op Q (fun w G =>
      admitted p cap o k (frame w) G ∧ ¬hasSource p cap o k (frame w)) ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 := by
  apply indexed k hk A op hop inv (emptyKey p o.tries) Q _
    (fun w => selectedKey p cap o k (frame w)) (fun x => unsupported p o.tries cap x)
  · intro x
    exact (unsupported_rate p o.tries cap width hh x k).mono_right
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk))
  · exact fun _ _ h => missing_mark _ _ _ _ _ _ h.1 h.2

theorem failure_fixed (width : p.count ≤ 256) (hk : recoverySlots p ≤ k) :
    Qrom.probability A op Q (fun w G =>
      admitted p cap o k (frame w) G ∧ ¬recovered p cap o k (frame w) G) ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 := by
  have count : 264 ≤ k :=
    (Nat.le_add_right 264 p.vars).trans ((Nat.le_add_right _ _).trans hk)
  exact indexed k count A op hop inv (emptyKey p o.tries) Q _
    (fun w => selectedKey p cap o k (frame w))
    (fun _ ys => ¬Covered p (fun i => challenge p (ys i)))
    (fun _ => miss_rate_264 p width k hk)
    (fun _ _ h => failure_mark _ _ _ _ _ _ h.1 h.2)

end Cryptix.CertiAkita.RootBatch

import CryptixProofs.CertiAkita.OuterChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adaptive error of a complete sum-check stage

The final evaluation oracle can use the same randomness as the prover.
Its false-evaluation event is charged separately. The chain hash is
modeled as one uniform function on the finite, injectively framed keys.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterRound

open Fp128 Cryptix.CertiBlake2b Cryptix.CertiFRI.Oracle
open scoped Classical
set_option exponentiation.threshold 512

variable {s : Stage} {n : ℕ}

def Claim.miss (c : Claim) (f : Tables) (H : Key s n → Digest64) : Prop :=
  c.initial ≠ cube (f c.anchor) n [] ∧
    ∃ out, c.replayWith H = some out ∧ out.value = f c.anchor out.point

theorem Claim.miss_mark (c : Claim) (f : Tables) (H : Key s n → Digest64)
    (h : c.miss f H) :
    ∃ k d, (k,d) ∈ OracleReplay.trace H (c.program s n) ∧ k.mark f d := by
  obtain ⟨wrong,out,run,good⟩ := h
  unfold program
  unfold replayWith at run
  split at run
  · next fits =>
    rw [ite_eq_left fits]
    exact c.find_mark f H n c.anchor [] c.initial (Nat.zero_add _) wrong run good
  · contradiction

variable {W : Type} [Fintype W] (f : Tables) (hf : ∀ a, LowDegree s n (f a))
  (input : W → Claim) (A : Qrom.Prover (Key s n) Digest64 W) (Q : ℕ)

include hf in
theorem stage_bound :
    Qrom.probability A Qrom.xor Q (fun w H => (input w).miss f H) ≤
      16 * ((Q+1+n : ℕ) : ℝ)^2 * (5 / 2^268) + 2 * n / 2^512 := by
  have h := Qrom.trace_bound (fun w => (input w).program s n)
    (Key.mark f) (Key.mark_rate f hf) (by positivity) A Qrom.xor (Key.blank s n)
    Digest64.zero Qrom.xor_blank Q n (fun w H => (input w).miss f H)
    (fun w => (input w).program_cost s n) (fun w H => (input w).miss_mark f H)
  simpa only [Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using h

theorem stage_budget (Q n : ℕ) :
    16 * ((Q+1+n : ℕ) : ℝ)^2 * (5 / 2^268) + 2 * n / 2^512 ≤
      (((Q+1+n : ℕ) : ℝ) / 2^128)^2 / 32 := by
  let N : ℝ := ((Q+1+n : ℕ) : ℝ)
  have h : 1 ≤ N := by unfold N; exact_mod_cast (by omega : 1 ≤ Q+1+n)
  have hn : (n : ℝ) ≤ N := by unfold N; exact_mod_cast Nat.le_add_left _ _
  have hs : (n : ℝ) ≤ N^2 := hn.trans (by nlinarith)
  calc
    _ ≤ 16 * N^2 * (5 / 2^268) + 2 * N^2 / 2^512 := by gcongr
    _ = (16 * (5 / 2^268) + 2 / 2^512) * N^2 := by ring
    _ ≤ (1 / (2^128)^2 / 32) * N^2 := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg N)
    _ = (N / 2^128)^2 / 32 := by ring

include hf in
/-- Uniform random oracle, all n rounds at one stage, exact final value. -/
theorem stage_bound_128 :
    Qrom.probability A Qrom.xor Q (fun w H => (input w).miss f H) ≤
      (((Q+1+n : ℕ) : ℝ) / 2^128)^2 / 32 :=
  (stage_bound f hf input A Q).trans (stage_budget Q n)

include hf in
theorem stage_bound_64 (hQ : Q + 1 + n ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w H => (input w).miss f H) ≤ 1 / 2^133 := by
  have h : ((Q+1+n : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  refine (stage_bound_128 f hf input A Q).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 32 := by gcongr
    _ = _ := by norm_num

def Claim.falseEvaluation (c : Claim) (f : Tables)
    (H : Key s n → Digest64) (check : Result → Bool) : Prop :=
  ∃ out, c.replayWith H = some out ∧ check out = true ∧ out.value ≠ f c.anchor out.point

include hf in
/-- A real verifier must still justify the last check at this exact
anchor and point. There is no independence premise on the callback. -/
theorem verify_reduction (check : W → (Key s n → Digest64) → Result → Bool) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      let c := input w
      c.initial ≠ cube (f c.anchor) n [] ∧ c.verifyWith H (check w H) = true) ≤
    Qrom.probability A Qrom.xor Q
      (fun w H => (input w).falseEvaluation f H (check w H)) +
      (((Q+1+n : ℕ) : ℝ) / 2^128)^2 / 32 := by
  refine le_trans ?_ (add_le_add le_rfl (stage_bound_128 f hf input A Q))
  apply Qrom.probability_split
  rintro w H ⟨bad,ok⟩
  obtain ⟨out,run,pass⟩ := ((input w).verify_iff H _).mp ok
  by_cases h : out.value = f (input w).anchor out.point
  · exact Or.inr ⟨bad,out,run,h⟩
  · exact Or.inl ⟨out,run,pass,h⟩

end Cryptix.CertiAkita.OuterRound

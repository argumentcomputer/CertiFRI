import CryptixProofs.CertiAkita.V7SampleReplay
import CryptixProofs.CertiFRI.P3.HonestRunIdealSample
import CryptixProofs.CertiFRI.Theory.Oracle.Program

/-!
# Exact rejection rates on an independent-word input

The sampler is evaluated on a single uniform finite tape. Each read
takes the next word. For each coordinate its 64-word budget restarts
at the word immediately after the preceding coordinate's last read.
Unused words at the end of the tape have no effect.

The deterministic v7 replay theorems are separate. No distributional
premise is imposed on any concrete BLAKE2b transcript or its state.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Sample

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.HonestRunOracle
open Cryptix.CertiFRI.P3.ChallengerUniform Cryptix.CertiFRI.P3.HonestRunIdeal
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_const)

variable {α : Type} {n : ℕ}

theorem average (f : Option α → ℝ) {w : Rd (Option α)} (h : Within n w) :
    avg (fun xs : Tape n => f (sample w xs)) = eW f w := by
  have each (xs : Tape n) : f (sample w xs) = eW f (feed (List.ofFn xs) w) := by
    obtain ⟨a,done⟩ := h.complete xs
    rw [sample,done]
    rfl
  unfold avg
  simp only [each]
  rw [sum_eW_feed f n w,card_fun_uint64,mul_div_cancel_left₀ _ (by positivity)]

def hit [DecidableEq α] (x : α) (v : Option α) : ℝ :=
  if v = some x then 1 else 0

def success (v : Option α) : ℝ := if v.isSome then 1 else 0

private theorem base_hit (n : ℕ) (x : Goldilocks) :
    eW (hit x) (rejRd n) = acceptProb n := by
  rw [eW_rejRd]
  simp [hit]

private theorem base_success (n : ℕ) :
    eW success (rejRd n) = 1 - rejectProb n := by
  rw [eW_rejRd]
  simp [success,card_goldilocks_real]
  linarith [order_mul_acceptProb_add n]

private theorem scale (f : α → ℝ) (c : ℝ) (w : Rd α) :
    eW (fun x => c * f x) w = c * eW f w := by
  induction w with
  | done x => rfl
  | read k ih => rw [eW,eW];simp only [ih,← Finset.mul_sum,mul_div_assoc]
  | absorb obs u ih => exact ih

private theorem scale' (f : α → ℝ) (c : ℝ) (w : Rd α) :
    eW (fun x => f x * c) w = eW f w * c := by
  simp only [mul_comm _ c,scale]

private theorem product (n : ℕ) (g : Option GoldilocksExt5 → ℝ)
    (g₀ g₁ g₂ g₃ g₄ : Option Goldilocks → ℝ)
    (factors : ∀ a b c d e, g (join a b c d e) = g₀ a * (g₁ b * (g₂ c * (g₃ d * g₄ e)))) :
    eW g (extension n) = eW g₀ (rejRd n) * (eW g₁ (rejRd n) *
       (eW g₂ (rejRd n) * (eW g₃ (rejRd n) * eW g₄ (rejRd n)))) := by
  simp only [extension,eW_bind,eW,factors,scale,scale']

private theorem hit_join (x : GoldilocksExt5) (a b c d e : Option Goldilocks) :
    hit x (join a b c d e) =
      hit x.c0 a * (hit x.c1 b * (hit x.c2 c * (hit x.c3 d * hit x.c4 e))) := by
  cases x
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp [hit,join,← ite_and,and_comm]

private theorem success_join (a b c d e : Option Goldilocks) :
    success (join a b c d e) =
      success a * (success b * (success c * (success d * success e))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [join,success]

private theorem single (n : ℕ) :
    acceptProb n = (1 - rejectRate ^ n) / Goldilocks.order := by
  have hp : (Goldilocks.order : ℝ) ≠ 0 := by rw [order_real];norm_num
  rw [eq_div_iff hp,mul_comm,←rejectProb_eq]
  linarith [order_mul_acceptProb_add n]

theorem base_mass (n : ℕ) (x : Goldilocks) :
    avg (fun t : Tape n => if base n t = some x then (1 : ℝ) else 0) =
      (1 - rejectRate ^ n) / Goldilocks.order := by
  change avg (fun t : Tape n => hit x (sample (rejRd n) t)) = _
  rw [average _ (base_bound n),base_hit,single]

theorem ext_mass (n : ℕ) (x : GoldilocksExt5) :
    avg (fun t : Tape (5*n) => if ext n t = some x then (1 : ℝ) else 0) =
      ((1 - rejectRate ^ n) / Goldilocks.order) ^ 5 := by
  change avg (fun t : Tape (5*n) => hit x (sample (extension n) t)) = _
  rw [average _ (extension_bound n),product n (hit x) (hit x.c0) (hit x.c1)
    (hit x.c2) (hit x.c3) (hit x.c4) (hit_join x)]
  simp only [base_hit,single]
  ring

theorem base_returns (n : ℕ) :
    avg (fun t : Tape n => success (base n t)) = 1 - rejectRate ^ n := by
  unfold base
  rw [average _ (base_bound n),base_success,rejectProb_eq]

theorem ext_returns (n : ℕ) :
    avg (fun t : Tape (5*n) => success (ext n t)) = (1 - rejectRate ^ n) ^ 5 := by
  unfold ext
  rw [average _ (extension_bound n),product n success success success
    success success success success_join]
  simp only [base_success,rejectProb_eq]
  ring

private theorem complement {m : ℕ} [DecidableEq α] (f : Tape m → Option α) :
    avg (fun t => if f t = none then (1 : ℝ) else 0) =
      1 - avg (fun t => success (f t)) := by
  have one (v : Option α) : (if v = none then (1 : ℝ) else 0) + success v = 1 := by
    cases v <;> simp [success]
  rw [eq_sub_iff_add_eq,←avg_add]
  simp only [one,avg_const]

theorem base_none (n : ℕ) :
    avg (fun t : Tape n => if base n t = none then (1 : ℝ) else 0) = rejectRate ^ n := by
  rw [complement,base_returns,sub_sub_cancel]

theorem ext_none (n : ℕ) :
    avg (fun t : Tape (5*n) => if ext n t = none then (1 : ℝ) else 0) =
      1 - (1 - rejectRate ^ n) ^ 5 := by
  rw [complement,ext_returns]

private theorem positive {n : ℕ} (hn : n ≠ 0) : 0 < 1 - rejectRate ^ n := by
  have lo : 0 ≤ rejectRate := by norm_num [rejectRate]
  have hi : rejectRate < 1 := by norm_num [rejectRate]
  exact sub_pos.mpr (pow_lt_one₀ lo hi hn)

theorem base_conditional {n : ℕ} (hn : n ≠ 0) (x : Goldilocks) :
    avg (fun t : Tape n => if base n t = some x then (1 : ℝ) else 0) /
      avg (fun t : Tape n => success (base n t)) = 1 / Goldilocks.order := by
  rw [base_mass,base_returns,div_right_comm,div_self (positive hn).ne']

theorem ext_conditional {n : ℕ} (hn : n ≠ 0) (x : GoldilocksExt5) :
    avg (fun t : Tape (5*n) => if ext n t = some x then (1 : ℝ) else 0) /
      avg (fun t : Tape (5*n) => success (ext n t)) = 1 / (Goldilocks.order : ℝ)^5 := by
  rw [ext_mass,ext_returns,div_pow,div_right_comm,div_self (pow_pos (positive hn) _).ne']

/-- Exhaustion of a single 64-word coordinate in the independent-word
experiment. This is strictly less than 2⁻²⁰⁴⁸. -/
def exhaust64 : ℝ := rejectRate ^ 64

theorem exhaust64_eq : exhaust64 = ((2 ^ 32 - 1 : ℝ) / 2 ^ 64) ^ 64 := rfl

private theorem rate_lt {n : ℕ} (hn : n ≠ 0) : rejectRate ^ n < 1 / 2 ^ (32*n) := by
  have rate : rejectRate < 1 / 2 ^ 32 := by norm_num [rejectRate]
  have lo : 0 ≤ rejectRate := by norm_num [rejectRate]
  rw [pow_mul,←one_div_pow]
  exact pow_lt_pow_left₀ rate lo hn

theorem exhaust64_lt : exhaust64 < 1 / 2 ^ 2048 := by
  rw [exhaust64,show (2048 : ℕ) = 32*64 from rfl]
  generalize h : (64 : ℕ) = n
  exact rate_lt (n := n) (by omega)

private theorem five_bounds (r : ℝ) (hr : r ≤ 1) :
    1 - (1 - r) ^ 5 ≤ 5*r := by
  have h := one_add_mul_le_pow (a := -r) (by linarith) 5
  rw [← sub_eq_add_neg] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem base64 :
    avg (fun t : Tape 64 => if base 64 t = none then (1 : ℝ) else 0) = exhaust64 ∧
    ∀ x : Goldilocks, avg (fun t : Tape 64 => if base 64 t = some x then (1 : ℝ) else 0) =
      (1 - exhaust64) / Goldilocks.order :=
  ⟨base_none 64,base_mass 64⟩

theorem ext64 :
    avg (fun t : Tape 320 => if ext 64 t = none then (1 : ℝ) else 0) =
      1 - (1 - exhaust64) ^ 5 ∧
    ∀ x : GoldilocksExt5, avg (fun t : Tape 320 => if ext 64 t = some x then (1 : ℝ) else 0) =
      ((1 - exhaust64) / Goldilocks.order) ^ 5 :=
  ⟨ext_none 64,ext_mass 64⟩

theorem ext_lt {n : ℕ} (hn : n ≠ 0) :
    avg (fun t : Tape (5*n) => if ext n t = none then (1 : ℝ) else 0) < 5 / 2 ^ (32*n) := by
  rw [ext_none]
  have le : rejectRate ^ n ≤ 1 := (sub_pos.mp (positive hn)).le
  have bound := mul_lt_mul_of_pos_left (rate_lt hn) (show (0:ℝ) < 5 by norm_num)
  rw [← mul_div_assoc,mul_one] at bound
  exact lt_of_le_of_lt (five_bounds _ le) bound

theorem ext64_lt :
    avg (fun t : Tape 320 => if ext 64 t = none then (1 : ℝ) else 0) < 5 / 2 ^ 2048 := by
  rw [show (2048 : ℕ) = 32*64 from rfl]
  change avg (fun t : Tape (5*64) => if ext 64 t = none then (1 : ℝ) else 0) < 5 / 2 ^ (32*64)
  generalize h : (64 : ℕ) = n
  exact ext_lt (n := n) (by omega)

end Cryptix.CertiAkita.V7Sample

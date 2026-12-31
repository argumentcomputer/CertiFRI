import CryptixProofs.CertiAkita.AirReduction
import CryptixProofs.CertiAkita.AirKey

/-!
# Adaptive soundness of the combined arithmetic trace reduction

Fix a context, commitment and reference trace before sampling the
challenge oracle. The measured prover chooses both parts of the proof.
The authentication error is exactly the event of an accepted incorrect
packed scalar at the one derived point on that same commitment.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

set_option exponentiation.threshold 512

def Miss (n : ℕ) (ctx : Context) (cm : Commitment) (t : Trace) (proof : ByteArray)
    (H : Oracle n) : Prop :=
  ¬Valid n ctx cm t proof ∧ ∃ req, requestWith H ctx cm proof = some req ∧
    req.value = eval req.point (packed n t)

def FalseOpening (n : ℕ) (ctx : Context) (cm : Commitment) (t : Trace)
    (proof opening : ByteArray) (H : Oracle n) (check : Check) : Prop :=
  ∃ req, requestWith H ctx cm proof = some req ∧ check cm req opening = true ∧
    req.value ≠ eval req.point (packed n t)

theorem miss_mark {n : ℕ} {ctx : Context} {cm : Commitment} {t : Trace}
    {proof : ByteArray} {H : Oracle n} (h : Miss n ctx cm t proof H) :
    ∃ k d, (k,d) ∈ OracleReplay.trace H (program n ctx cm proof) ∧
      mark (bindTrace n ctx cm) t k d := by
  obtain ⟨bad,req,run,ok⟩ := h
  by_contra! clean
  exact bad (recover clean run ok)

theorem budget (Q V : ℕ) :
    16 * ((Q+1+V : ℕ) : ℝ)^2 * (31 / 2^268) + 2 * V / 2^512 ≤
      (((Q+1+V : ℕ) : ℝ) / 2^128)^2 / 8 := by
  let N : ℝ := ((Q+1+V : ℕ) : ℝ)
  have h : 1 ≤ N := by unfold N; exact_mod_cast (by omega : 1 ≤ Q+1+V)
  have hv : (V : ℝ) ≤ N := by unfold N; exact_mod_cast Nat.le_add_left _ _
  have hs : (V : ℝ) ≤ N^2 := hv.trans (by nlinarith)
  calc
    _ ≤ 16 * N^2 * (31 / 2^268) + 2 * N^2 / 2^512 := by gcongr
    _ = (16 * (31 / 2^268) + 2 / 2^512) * N^2 := by ring
    _ ≤ (1 / (2^128)^2 / 8) * N^2 := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg N)
    _ = (N / 2^128)^2 / 8 := by ring

variable {W : Type} [Fintype W] (n : ℕ) (ctx : Context) (cm : Commitment)
  (t : Trace) (proof : W → ByteArray) (A : Qrom.Prover (Key n) Digest64 W) (Q : ℕ)

/-- A single recording bound for the entire combined transcript. -/
theorem event_bound (P : W → Oracle n → Prop)
    (imp : ∀ w H, P w H → Miss n ctx cm t (proof w) H) :
    Qrom.probability A Qrom.xor Q P ≤
      16 * ((Q+1+queries n : ℕ) : ℝ)^2 * (31 / 2^268) + 2 * queries n / 2^512 := by
  have h := Qrom.trace_bound (fun w => program n ctx cm (proof w))
    (mark (bindTrace n ctx cm) t) (mark_rate (bindTrace n ctx cm) t)
    (by positivity) A Qrom.xor (Key.blank n) Digest64.zero Qrom.xor_blank Q
    (queries n) P (fun _ => program_cost ..) (fun w H hp => miss_mark (imp w H hp))
  simpa only [Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using h

theorem miss_bound_128 :
    Qrom.probability A Qrom.xor Q (fun w H => Miss n ctx cm t (proof w) H) ≤
      (((Q+1+queries n : ℕ) : ℝ) / 2^128)^2 / 8 :=
  (event_bound n ctx cm t proof A Q _ (fun _ _ h => h)).trans (budget ..)

/-- The opening algorithm may depend on the same oracle. The bound
retains its joint error at the actual request, including the last link. -/
theorem verify_reduction (opening : W → ByteArray) (check : W → Oracle n → Check) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      ¬Valid n ctx cm t (proof w) ∧
      verifyWith H ctx cm (proof w) (opening w) (check w H) = true) ≤
    Qrom.probability A Qrom.xor Q (fun w H =>
      FalseOpening n ctx cm t (proof w) (opening w) H (check w H)) +
      (((Q+1+queries n : ℕ) : ℝ) / 2^128)^2 / 8 := by
  refine le_trans ?_ (add_le_add le_rfl (miss_bound_128 n ctx cm t proof A Q))
  apply Qrom.probability_split
  rintro w H ⟨bad,ok⟩
  obtain ⟨req,run,pass⟩ := (verify_iff ..).mp ok
  by_cases he : req.value = eval req.point (packed n t)
  · exact Or.inr ⟨bad,req,run,he⟩
  · exact Or.inl ⟨req,run,pass,he⟩

theorem miss_bound_64 (hQ : Q + 1 + queries n ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w H => Miss n ctx cm t (proof w) H) ≤ 1 / 2^131 := by
  have h : ((Q+1+queries n : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  refine (miss_bound_128 n ctx cm t proof A Q).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 8 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.OuterAir

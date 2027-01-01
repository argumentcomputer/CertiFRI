import CryptixProofs.CertiAkita.DirectPairBudget

/-!
# A comparison bound without a minimum key probability

Cauchy-Schwarz combines the fresh conflict rate with the expected
sum of conditional disagreement probabilities over visible keys.
Only keys supporting an actual disagreement contribute. This form
is useful when many different keys are possible but few can be
opened inconsistently. A quantitative support bound remains an
obligation for the chosen measurement plan.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

open ExtractMeter (Strategy keyWidth)
open Meter (Word bits Format)
open Refresh (Threshold)
open OracleReplay (trace trace_length_le)

namespace Overlap
open Refresh (numerator outsideMass outside_pos outside_nonneg fresh conditional)

variable {W K Y : Type} [Fintype W] (mask : Space → Prop)
    (S : Samples (World W) (Hash × K) Y) (D : World W → World W → Prop)

def weight (k : Hash × K) :=
  outsideMass mask k.1 * (numerator S D k / (S.total k)^2)

def spread := ∑ k ∈ S.keys, weight mask S D k

theorem weight_nonneg (k : Hash × K) : 0 ≤ weight mask S D k :=
  mul_nonneg (outside_nonneg ..)
    (div_nonneg (Refresh.numerator_bounds S D k).1 (sq_nonneg _))

theorem nonneg : 0 ≤ spread mask S D :=
  Finset.sum_nonneg fun k _ => weight_nonneg mask S D k

theorem weight_le (k : Hash × K) : weight mask S D k ≤ outsideMass mask k.1 := by
  apply mul_le_of_le_one_right (outside_nonneg ..)
  have h := (Refresh.numerator_bounds S D k).2
  by_cases live : S.total k = 0
  · rw [live,zero_pow (by decide : 2 ≠ 0),div_zero]
    exact zero_le_one
  · exact (div_le_one (sq_pos_of_ne_zero live)).mpr (by rwa [sq])

private theorem identity (u d t : ℝ) (h : 0 < d) :
    (u/t)^2 = (d*(u/t^2))*(u/d) := by
  rw [div_pow]
  calc
    u^2 / t^2 = (d/d) * (u^2 / t^2) := by rw [div_self h.ne',one_mul]
    _ = _ := by ring

theorem cs (ok : Refresh.Aligned mask S) :
    (conditional S D)^2 ≤ spread mask S D * fresh mask S D := by
  rw [Refresh.fresh_eq mask S D ok]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun k _ => weight_nonneg mask S D k
  · exact fun k _ => div_nonneg (Refresh.numerator_bounds S D k).1 (outside_nonneg ..)
  · intro k hk
    have entry : ∃ a, S.key a = k := by
      simpa only [Samples.keys,Finset.mem_image,Finset.mem_univ,true_and] using hk
    obtain ⟨a,rfl⟩ := entry
    exact (identity _ _ _ (by rw [ok]; exact outside_pos ..)).le

theorem bound (ok : Refresh.Aligned mask S) {rate : ℝ} (realized : fresh mask S D ≤ rate) :
    conditional S D ≤ Real.sqrt (spread mask S D * rate) :=
  Real.le_sqrt_of_sq_le ((cs mask S D ok).trans
    (mul_le_mul_of_nonneg_left realized (nonneg mask S D)))

def active (H : Hash) :=
  S.keys.filter fun k => k.1 = hide mask H ∧ 0 < numerator S D k

def average :=
  ∑ H : Hash, (1 / (Fintype.card Hash:ℝ)) * ((active mask S D H).card:ℝ)

theorem average_eq : average mask S D =
    ∑ k ∈ S.keys, if 0 < numerator S D k then outsideMass mask k.1 else 0 := by
  have card (H : Hash) : ((active mask S D H).card:ℝ) =
      ∑ k ∈ S.keys, if k.1 = hide mask H ∧ 0 < numerator S D k then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [average,card,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases live : 0 < numerator S D k
  · rw [ite_eq_left live,outsideMass]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases eq : k.1 = hide mask H
    · rw [ite_eq_left ⟨eq,live⟩,ite_eq_left eq.symm,mul_one]
    · rw [ite_eq_right (fun h => eq h.1),ite_eq_right (Ne.symm eq),mul_zero]
  · simp only [live,and_false,ite_false,mul_zero,Finset.sum_const_zero]

theorem spread_le : spread mask S D ≤ average mask S D := by
  rw [average_eq]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · exact weight_le mask S D k
  · next h =>
    have zero := le_antisymm (le_of_not_gt h) (Refresh.numerator_bounds S D k).1
    rw [weight,zero,zero_div,mul_zero]

theorem average_le {n : ℕ} (cap : ∀ H, (active mask S D H).card ≤ n) :
    average mask S D ≤ n := by
  have step : average mask S D ≤
      ∑ _ : Hash, (1 / (Fintype.card Hash:ℝ)) * (n:ℝ) := by
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Nat.cast_le.mpr (cap H)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,one_div,
    mul_inv_cancel₀ (by positivity),one_mul] at step
  exact step

end Overlap

end Cryptix.CertiAkita.Direct.Product.Physical.Pair

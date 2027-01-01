import CryptixProofs.CertiAkita.DirectSignedRefresh

/-!
# Recovering a pair term from two fresh draws

The keys carry an outside oracle and a label. Keep the outside
oracle fixed, resample the hidden portion once, and retest the
label on the second outcome. The two measured masses include
their respective admission indicators and uniform oracle factors.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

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

namespace Refresh
open ExtractRegistry (Basis)

variable {W K Y : Type} [Fintype W] (mask : Space → Prop)
    (S : Samples (World W) (Hash × K) Y) (D : World W → World W → Prop)

def numerator (k : Hash × K) :=
  ∑ a ∈ S.fiber k, ∑ b ∈ S.fiber k, if D a b then S.mass a * S.mass b else 0

def conditional := ∑ k ∈ S.keys, numerator S D k / S.total k

def second (a b : World W) := if S.key b = S.key a ∧ D a b then S.mass b else 0

def fresh :=
  ∑ a, S.mass a * ∑ J : Hash, ∑ i : Basis W, second S D a (join mask J a.1,i)

def Aligned := ∀ a, (S.key a).1 = hide mask a.1

theorem fresh_entry (aligned : Aligned mask S) (k : Hash × K)
    (a : World W) (ha : a ∈ S.fiber k) :
    (∑ J : Hash, ∑ i : Basis W, second S D a (join mask J a.1,i)) =
      (∑ b ∈ S.fiber k, if D a b then S.mass b else 0) / outsideMass mask k.1 := by
  have h : S.key a = k := by
    simpa only [Samples.fiber,Finset.mem_filter,Finset.mem_univ,true_and] using ha
  have out : k.1 = hide mask a.1 := h ▸ aligned a
  rw [out,eq_div_iff (outside_pos mask a.1).ne',complete_world,Samples.fiber,Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases yes : S.key b = k
  · have other := (aligned b).symm.trans ((congrArg Prod.fst yes).trans out)
    simp only [second,h,ite_eq_left other,yes,ite_true,true_and]
  · simp only [second,h,yes,false_and,ite_false,ite_self]

theorem fresh_eq (aligned : Aligned mask S) :
    fresh mask S D = ∑ k ∈ S.keys, numerator S D k / outsideMass mask k.1 := by
  unfold fresh
  rw [S.regroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [numerator,Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [fresh_entry mask S D aligned k a ha,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · rfl
  · exact mul_zero _

def rare (r : ℝ) :=
  ∑ k ∈ S.keys, if S.total k < r * outsideMass mask k.1 then S.total k else 0

theorem numerator_bounds (k : Hash × K) :
    0 ≤ numerator S D k ∧ numerator S D k ≤ S.total k * S.total k := by
  constructor
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split
    · exact mul_nonneg (S.nonneg _) (S.nonneg _)
    · exact le_rfl
  · rw [Samples.total,Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (S.nonneg _) (S.nonneg _)

private theorem ratio (r d a b : ℝ) (hr : 0 < r) (hd : 0 < d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (small : b ≤ a*a) :
    b/a ≤ (if a < r*d then a else 0) + b/d/r := by
  split
  · have limit : b/a ≤ a := by
      rcases ha.eq_or_lt with zero|positive
      · rw [← zero,div_zero]
      · exact (div_le_iff₀ positive).mpr small
    exact limit.trans (le_add_of_nonneg_right (by positivity))
  · next h =>
    rw [zero_add,div_div,mul_comm d r]
    exact div_le_div_of_nonneg_left hb (mul_pos hr hd) (le_of_not_gt h)

theorem cap (aligned : Aligned mask S) (r : ℝ) (hr : 0 < r) :
    conditional S D ≤ rare mask S r + fresh mask S D / r := by
  rw [conditional,rare,fresh_eq mask S D aligned,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have pos : 0 < outsideMass mask k.1 := by
    have hit : ∃ a, S.key a = k := by
      simpa only [Samples.keys,Finset.mem_image,Finset.mem_univ,true_and] using hk
    obtain ⟨a,rfl⟩ := hit
    rw [aligned]
    exact outside_pos _ _
  exact ratio _ _ _ _ hr pos (S.total_nonneg k) (numerator_bounds S D k).1
    (numerator_bounds S D k).2

end Refresh

end Cryptix.CertiAkita.Direct.Product.Physical

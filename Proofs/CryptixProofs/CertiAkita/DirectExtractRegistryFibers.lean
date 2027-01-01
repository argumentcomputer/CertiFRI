import CryptixProofs.CertiAkita.DirectSequenceQrom

/-!
# A registry selected from finite measured outcomes

Group outcomes only by the information a verifier registry may use.
Within a group, choose a label minimizing the mass that disagrees
with it. The discarded mass is bounded by disagreement between two
conditional readouts. A zero-mass group contributes exactly zero.
No sampler for a conditional distribution is assumed efficient here.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry
open scoped Classical

variable {Ω K Y : Type} [Fintype Ω] [Inhabited Y]

/-- A finite subdistribution with visible keys and readout labels. -/
structure Samples (Ω K Y : Type) where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  key : Ω → K
  read : Ω → Y

namespace Samples

variable (s : Samples Ω K Y)

def fiber (k : K) := Finset.univ.filter fun x => s.key x = k

def keys := Finset.univ.image s.key

def total (k : K) := ∑ x ∈ s.fiber k, s.mass x

def miss (k : K) (v : Y) := ∑ x ∈ s.fiber k, if s.read x ≠ v then s.mass x else 0

def labels (k : K) := insert default ((s.fiber k).image s.read)

theorem exists_mode (k : K) :
    ∃ v ∈ s.labels k, ∀ w ∈ s.labels k, s.miss k v ≤ s.miss k w :=
  Finset.exists_min_image _ _ ⟨default,Finset.mem_insert_self ..⟩

def mode (k : K) := (s.exists_mode k).choose

theorem mode_le (k : K) (x : Ω) (hx : x ∈ s.fiber k) :
    s.miss k (s.mode k) ≤ s.miss k (s.read x) :=
  (s.exists_mode k).choose_spec.2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

def disagree (k : K) :=
  ∑ x ∈ s.fiber k, s.mass x * s.miss k (s.read x)

def pairLoss := ∑ k ∈ s.keys, s.disagree k / s.total k

def charge (x : Ω) := if s.read x ≠ s.mode (s.key x) then s.mass x else 0

theorem charge_ne (x : Ω) (h : s.read x ≠ s.mode (s.key x)) : s.charge x = s.mass x :=
  ite_eq_left h

theorem charge_nonneg (x : Ω) : 0 ≤ s.charge x := by
  unfold charge
  split
  · exact s.nonneg _
  · exact le_rfl

def loss := ∑ x, s.charge x

omit [Inhabited Y] in
theorem total_nonneg (k : K) : 0 ≤ s.total k :=
  Finset.sum_nonneg fun x _ => s.nonneg x

omit [Inhabited Y] in
theorem miss_le (k : K) (v : Y) : s.miss k v ≤ s.total k := by
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  · exact s.nonneg _

omit [Inhabited Y] in
theorem disagree_nonneg (k : K) : 0 ≤ s.disagree k := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg (s.nonneg x) ?_
  refine Finset.sum_nonneg fun y _ => ?_
  split
  · exact s.nonneg _
  · exact le_rfl

/-- No division by the probability of obtaining an accepted *packet*.
Only the recomputed mass of the visible key occurs in the denominator. -/
theorem fiber_loss (k : K) : s.miss k (s.mode k) ≤ s.disagree k / s.total k := by
  rcases (s.total_nonneg k).eq_or_lt with hz | ht
  · exact (s.miss_le _ _).trans (by rw [← hz,div_zero])
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm,total,Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (s.mode_le k x hx) (s.nonneg x)

omit [Inhabited Y] in
theorem regroup (f : Ω → ℝ) :
    (∑ x, f x) = ∑ k ∈ s.keys, ∑ x ∈ s.fiber k, f x := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq_of_mem]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

theorem loss_le : s.loss ≤ s.pairLoss := by
  unfold loss charge
  rw [s.regroup]
  refine Finset.sum_le_sum fun k _ => le_trans ?_ (s.fiber_loss k)
  refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
  have eq := (Finset.mem_filter.mp hx).2
  rw [eq]

omit [Inhabited Y] in
/-- Convert conditional disagreement into unconditioned pairs.
All keys below the chosen mass threshold are charged in full. -/
theorem threshold (r : ℝ) (positive : 0 < r) :
    s.pairLoss ≤ (∑ k ∈ s.keys, if s.total k < r then s.total k else 0) +
      (∑ k ∈ s.keys, s.disagree k) / r := by
  rw [pairLoss,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · refine le_add_of_le_of_nonneg ?_ (div_nonneg (s.disagree_nonneg k) positive.le)
    rcases (s.total_nonneg k).eq_or_lt with hz | ht
    · rw [← hz,div_zero]
    apply (div_le_iff₀ ht).mpr
    conv => rhs; lhs; rw [total]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (s.miss_le k _) (s.nonneg x)
  · next notRare =>
    rw [zero_add]
    exact div_le_div_of_nonneg_left (s.disagree_nonneg k) positive (le_of_not_gt notRare)

end Samples
end Cryptix.CertiAkita.Direct.ExtractRegistry

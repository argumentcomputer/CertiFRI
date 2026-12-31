import CryptixProofs.CertiFRI.Theory.Zk.MassLemmas

/-!
# Total variation for a randomized wrapper and public coins

The wrapper sees only the joint view and a fresh independent uniform
seed. Retry, length, failure and other observables can be included in the
finite output. This proof concerns classical views.
-/

namespace Cryptix.CertiAkita.BlindedHop

open Cryptix.CertiFRI.Zk

variable {R S U A B : Type*} [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype U]

/-- A deterministic map with extra independent uniform coins. -/
def wrapped (wrap : A → U → B) (f : R → A) (p : R × U) : B :=
  wrap (f p.1) p.2

omit [Fintype B] in
private theorem wrap_mass (wrap : A → U → B) (f : R → A) (b : B) :
    unifMass (wrapped wrap f) b = ∑ a : A, unifMass f a * unifMass (wrap a) b := by
  rw [← unifExpect_eq_sum_unifMass f (fun a => unifMass (wrap a) b)]
  exact unifMass_prod_eq (fun r => wrap (f r)) b

/-- The same randomized wrapper preserves an upper bound on total
variation, even when the two underlying coin spaces differ. -/
theorem data_processing [Nonempty U] (wrap : A → U → B) (f : R → A) (g : S → A) :
    tvDist (wrapped wrap f) (wrapped wrap g) ≤ tvDist f g := by
  unfold tvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ b : B, ∑ a : A, |unifMass f a - unifMass g a| * unifMass (wrap a) b := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      rw [wrap_mass, wrap_mass, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum (fun a _ => ?_)
      rw [← sub_mul, abs_mul, abs_of_nonneg (unifMass_nonneg (wrap a) b)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_unifMass, mul_one]

/-- Sample a public uniform coin and keep it alongside its conditional
view. Both the observer and the wrapper can use the coin. -/
def tagged (f : U → R → A) (p : U × R) : U × A := (p.1, f p.1 p.2)

omit [Fintype A] in
private theorem tagged_mass (f : U → R → A) (u : U) (a : A) :
    unifMass (tagged f) (u,a) = unifMass (f u) a / Fintype.card U := by
  classical
  have section_mass (v : U) :
      unifMass (fun r => (v, f v r)) (u,a) = if v = u then unifMass (f u) a else 0 := by
    by_cases hv : v = u <;> simp [unifMass, hv]
  rw [show tagged f = fun p => (p.1,f p.1 p.2) from rfl,
    unifMass_prod_eq (fun v r => (v, f v r))]
  simp only [section_mass, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem tagged_tv (f : U → R → A) (g : U → S → A) :
    tvDist (tagged f) (tagged g) = (∑ u, tvDist (f u) (g u)) / Fintype.card U := by
  unfold tvDist
  rw [Fintype.sum_prod_type]
  simp only [tagged_mass, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_div,
    ← Finset.mul_sum, mul_div_assoc]

theorem at_most_one [Nonempty R] [Nonempty S] (f : R → A) (g : S → A) :
    tvDist f g ≤ 1 := by
  unfold tvDist
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ a : A, (unifMass f a + unifMass g a) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum (fun a _ => ?_)
      have h := abs_sub (unifMass f a) (unifMass g a)
      simpa only [abs_of_nonneg (unifMass_nonneg f a), abs_of_nonneg (unifMass_nonneg g a)]
        using h
    _ = _ := by rw [Finset.sum_add_distrib, sum_unifMass, sum_unifMass]; norm_num

/-- One bad value of a uniform public coin. No conditioning on it is
needed by the observer. -/
theorem tagged_one_exception [Nonempty R] [Nonempty S]
    (f : U → R → A) (g : U → S → A) (bad : U)
    (ok : ∀ u, u ≠ bad → tvDist (f u) (g u) = 0) :
    tvDist (tagged f) (tagged g) ≤ 1 / (Fintype.card U : ℝ) := by
  rw [tagged_tv, Finset.sum_eq_single_of_mem bad (Finset.mem_univ _) (fun u _ hu => ok u hu)]
  exact div_le_div_of_nonneg_right (at_most_one _ _) (by positivity)

end Cryptix.CertiAkita.BlindedHop

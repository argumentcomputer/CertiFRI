import CryptixProofs.CertiAkita.DirectForkTailTrace

/-!
# Event mass and costs on actual retained outcomes

All observables use the same measured anchor and the same family
of replacement digests and work words. To compare two observables
it suffices to compare them on supported families. No measurability
or sampling hypothesis is imposed on their descriptions.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

abbrev Event (W : Type) (a : Profile) := Hash → W → Replies W a → Prop
abbrev Payoff (W : Type) (a : Profile) := Hash → W → Replies W a → ℝ

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P : W → Hash → Prop) (R : ℕ)

def mass (test : Event W a) :=
  avg fun H => ∑ t : Delays a R, ∑ w, ∑ zs,
    if test H w zs then weight A Q a d P H t w zs else 0

def weighted (cost : Payoff W a) :=
  avg fun H => ∑ t : Delays a R, ∑ w, ∑ zs,
    weight A Q a d P H t w zs * cost H w zs

theorem weighted_const (c : ℝ) :
    weighted A Q a d P R (fun _ _ _ => c) = neighbors A Q a d P R * c := by
  rw [law]
  simp only [weighted,avg,← Finset.sum_mul,div_mul_eq_mul_div]

theorem weighted_add (f g : Payoff W a) :
    weighted A Q a d P R (fun H w zs => f H w zs + g H w zs) =
      weighted A Q a d P R f + weighted A Q a d P R g := by
  simp only [weighted,mul_add,Finset.sum_add_distrib,avg_add]

theorem weighted_mono {f g : Payoff W a}
    (le : ∀ H w zs, Supported a d P H w zs → f H w zs ≤ g H w zs) :
    weighted A Q a d P R f ≤ weighted A Q a d P R g := by
  refine avg_mono fun H => Finset.sum_le_sum fun t _ =>
    Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun zs _ => ?_
  by_cases zero : weight A Q a d P H t w zs = 0
  · rw [zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (le H w zs (support A Q a d P H t w zs zero).2) (weight_nn ..)

theorem mass_weighted (test : Event W a) :
    mass A Q a d P R test =
      weighted A Q a d P R (fun H w zs => if test H w zs then 1 else 0) := by
  simp only [mass,weighted,mul_ite,mul_one,mul_zero]

theorem mass_mono {f g : Event W a}
    (imp : ∀ H w zs, Supported a d P H w zs → f H w zs → g H w zs) :
    mass A Q a d P R f ≤ mass A Q a d P R g := by
  rw [mass_weighted,mass_weighted]
  apply weighted_mono
  intro H w zs ok
  by_cases hit : f H w zs
  · rw [ite_eq_left hit,ite_eq_left (imp H w zs ok hit)]
  · rw [ite_eq_right hit]
    split <;> first | exact le_rfl | exact zero_le_one

theorem split_mass (test : Event W a) :
    neighbors A Q a d P R =
      mass A Q a d P R test + mass A Q a d P R (fun H w zs => ¬test H w zs) := by
  rw [mass_weighted,mass_weighted,← weighted_add]
  have one := weighted_const A Q a d P R 1
  rw [mul_one] at one
  refine one.symm.trans (congrArg (weighted A Q a d P R) ?_)
  funext H w zs
  by_cases hit : test H w zs <;> simp [hit]

theorem mass_nn (test : Event W a) : 0 ≤ mass A Q a d P R test := by
  unfold mass
  refine avg_zero.symm.le.trans (avg_mono fun H => ?_)
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun zs _ => ?_
  split
  · exact weight_nn ..
  · exact le_rfl

theorem mass_upper (test : Event W a) :
    mass A Q a d P R test ≤ probability A xor Q P := by
  refine le_trans ?_ (neighbors_le A Q a d P R)
  rw [split_mass A Q a d P R test]
  exact le_add_of_nonneg_right (mass_nn ..)

theorem mass_witness {test : Event W a} (pos : 0 < mass A Q a d P R test) :
    ∃ (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a), 0 < weight A Q a d P H t w zs ∧
      count t ≤ R ∧ Supported a d P H w zs ∧ test H w zs := by
  by_contra none
  apply pos.ne'
  have zero (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a) :
      (if test H w zs then weight A Q a d P H t w zs else 0) = 0 := by
    split
    · next hit =>
      by_contra nz
      obtain ⟨duration,ok⟩ := support A Q a d P H t w zs nz
      exact none ⟨H,t,w,zs,lt_of_le_of_ne (weight_nn ..) (Ne.symm nz),duration,ok,hit⟩
    · rfl
  simp only [mass,zero,Finset.sum_const_zero,avg_zero]

end Cryptix.CertiAkita.Direct.Fork.Tail

import CryptixProofs.CertiFRI.Theory.Zk.PolyBlinding

/-!
# Pushforward masses into arbitrary types

`unifMass F y` is the probability that `F ω = y` for uniform `ω`. The lemmas of
`PolyBlinding.lean` about post-composition need a finite target; here the target is arbitrary
(for instance a type of polynomials), which the finite image of `F` makes harmless.

* `unifMass_comp_eq_sum`: the mass of `h ∘ F` at `z` is the sum of the masses of `F` over any
  finite set containing its image, restricted to the preimage of `z`.
* `unifMass_comp_eq_of_eq'`: identical distributions stay identical after post-composition.
* `unifMass_prod_eq`: the mass of a function on a product is the average over the first factor
  of the masses of its sections.
* `unifMass_prod_congr`: two functions on products whose sections have identical distributions
  have identical distributions.
* `unifMass_eq_of_isUniformPushforward`: two uniform pushforwards onto the same finite type
  have identical distributions.
-/

namespace Cryptix.CertiFRI.Zk

open scoped BigOperators

section MassLemmas

open Classical in
theorem unifMass_comp_eq_sum {Ω α β : Type*} [Fintype Ω] (F : Ω → α) (h : α → β) (z : β)
    (S : Finset α) (hS : ∀ ω, F ω ∈ S) :
    unifMass (h ∘ F) z = ∑ y ∈ S, if h y = z then unifMass F y else 0 := by
  unfold unifMass
  have key : (∑ ω : Ω, if (h ∘ F) ω = z then (1 : ℝ) else 0) =
      ∑ y ∈ S, if h y = z then (∑ ω : Ω, if F ω = y then (1 : ℝ) else 0) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := F)
      (fun ω _ => hS ω)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter]
    split_ifs with hy
    · refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hω : F ω = y <;> simp [hω, hy]
    · refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hω : F ω = y <;> simp [hω, hy]
  rw [key, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

theorem unifMass_comp_eq_of_eq' {Ω₁ Ω₂ α β : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {F₁ : Ω₁ → α} {F₂ : Ω₂ → α} (hF : ∀ y, unifMass F₁ y = unifMass F₂ y) (h : α → β)
    (z : β) : unifMass (h ∘ F₁) z = unifMass (h ∘ F₂) z := by
  classical
  let S := Finset.univ.image F₁ ∪ Finset.univ.image F₂
  rw [unifMass_comp_eq_sum F₁ h z S (fun ω => Finset.mem_union_left _ (by simp)),
    unifMass_comp_eq_sum F₂ h z S (fun ω => Finset.mem_union_right _ (by simp))]
  refine Finset.sum_congr rfl fun y _ => by simp only [hF y]

theorem unifMass_prod_eq {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] (H : Ω₁ → Ω₂ → α)
    (y : α) :
    unifMass (fun p : Ω₁ × Ω₂ => H p.1 p.2) y =
      (∑ ω₁, unifMass (H ω₁) y) / Fintype.card Ω₁ := by
  classical
  unfold unifMass
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card Ω₂ : ℝ)]

theorem unifMass_prod_congr {Ω₁ Ω₂ Ω₃ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
    (H : Ω₁ → Ω₂ → α) (H' : Ω₁ → Ω₃ → α)
    (h : ∀ ω₁ y, unifMass (H ω₁) y = unifMass (H' ω₁) y) (y : α) :
    unifMass (fun p : Ω₁ × Ω₂ => H p.1 p.2) y = unifMass (fun p : Ω₁ × Ω₃ => H' p.1 p.2) y := by
  rw [unifMass_prod_eq, unifMass_prod_eq]
  simp only [h]

theorem unifMass_eq_of_isUniformPushforward {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype α] {F₁ : Ω₁ → α} {F₂ : Ω₂ → α} (h₁ : IsUniformPushforward F₁)
    (h₂ : IsUniformPushforward F₂) (y : α) : unifMass F₁ y = unifMass F₂ y := by
  rw [h₁ y, h₂ y]

end MassLemmas

end Cryptix.CertiFRI.Zk

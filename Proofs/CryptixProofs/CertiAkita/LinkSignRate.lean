import CryptixProofs.CertiAkita.LinkSignCell
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent

/-!
# Counting the sign probes that satisfy the centered bound

Fix one violating cell before drawing the signs. The complement
of the good set and its three translates cover the entire space.
The maps on the two sign coordinates are involutions. No union over
matrix coordinates is needed.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkSign


open Cryptix.CertiFRI.Oracle

theorem four_rate {A : Type*} [Fintype A] (P : A → Prop) (f g h : A → A)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (hh : Function.Involutive h)
    (miss : ∀ x, P x → P (f x) → P (g x) → P (h x) → False) :
    FractionLE P (3/4) := by
  classical
  let B := Finset.univ.filter (fun x => ¬P x)
  have bad {x : A} (no : ¬P x) : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
  have cover : Finset.univ ⊆ B ∪ (B.image f ∪ (B.image g ∪ B.image h)) := by
    intro x _
    apply Finset.mem_union.mpr
    by_cases px : P x
    · right
      apply Finset.mem_union.mpr
      by_cases pf : P (f x)
      · right
        apply Finset.mem_union.mpr
        by_cases pg : P (g x)
        · exact .inr (Finset.mem_image.mpr ⟨h x,bad (miss x px pf pg),hh x⟩)
        · exact .inl (Finset.mem_image.mpr ⟨g x,bad pg,hg x⟩)
      · exact .inl (Finset.mem_image.mpr ⟨f x,bad pf,hf x⟩)
    · exact .inl (bad px)
  have capacity : (Finset.univ : Finset A).card ≤ 4 * B.card := by
    refine (Finset.card_le_card cover).trans ?_
    have u := Finset.card_union_le B (B.image f ∪ (B.image g ∪ B.image h))
    have v := Finset.card_union_le (B.image f) (B.image g ∪ B.image h)
    have w := Finset.card_union_le (B.image g) (B.image h)
    have cf : (B.image f).card ≤ B.card := Finset.card_image_le
    have cg : (B.image g).card ≤ B.card := Finset.card_image_le
    have ch : (B.image h).card ≤ B.card := Finset.card_image_le
    omega
  refine ⟨Finset.univ \ B,?_,?_⟩
  · have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have size : 4 * (Finset.univ \ B).card ≤ 3 * Fintype.card A := by
      rw [← Finset.card_univ]
      omega
    have cast : (4 : ℝ) * (Finset.univ \ B).card ≤ 3 * Fintype.card A := by
      exact_mod_cast size
    linarith only [cast]
  · intro x px
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hx => (Finset.mem_filter.mp hx).2 px⟩

variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

theorem one_rate (X : I → J → K) (bad : Bad X) : FractionLE (Good X) (3/4) := by
  obtain ⟨i,j,outside⟩ := bad
  let f : Draw I J → Draw I J := fun d => (toggle i d.1,d.2)
  let g : Draw I J → Draw I J := fun d => (d.1,toggle j d.2)
  let h : Draw I J → Draw I J := fun d => (toggle i d.1,toggle j d.2)
  apply four_rate (Good X) f g h
  · intro d
    simp only [f,toggle_twice]
  · intro d
    simp only [g,toggle_twice]
  · intro d
    simp only [h,toggle_twice]
  · intro d base left right both
    exact outside (four X i j d.1 d.2 base left right both)

theorem independent {A : Type*} [Fintype A] (P : A → Prop) {ε : ℝ} (rate : FractionLE P ε)
    (k : ℕ) : FractionLE (fun draws : Fin k → A => ∀ j, P (draws j)) (ε^k) := by
  obtain ⟨s,hs,mem⟩ := rate
  refine ⟨Fintype.piFinset (fun _ : Fin k => s),?_,fun draws good =>
    Fintype.mem_piFinset.mpr fun j => mem _ (good j)⟩
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow]
  simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hs k

theorem many_rate (X : I → J → K) (bad : Bad X) (k : ℕ) :
    FractionLE (fun draws : Fin k → Draw I J => ∀ j, Good X (draws j)) ((3/4 : ℝ)^k) :=
  independent _ (one_rate X bad) k

end Cryptix.CertiAkita.LinkSign

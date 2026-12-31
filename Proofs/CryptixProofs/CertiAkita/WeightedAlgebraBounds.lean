import CryptixProofs.CertiAkita.WeightedAlgebra

/-!
# Bad draws for the two simultaneous WHIR functionals

A candidate tuple must pass both dot products with the same challenge.
Choose the first nonzero discrepancy *before* sampling. Thus its degree
is paid once per tuple. Candidate lists include all tuples above the
specified agreement threshold. No particular choice by the prover
needs to be guessed before the draw.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open scoped Classical


variable {m n : ℕ}

def mix (v : Fin n → Fp5Model) (r : Fp5Model) : Fp5Model :=
  ∑ i, r^i.val * v i

def mixPoly (v : Fin n → Fp5Model[X]) (r : Fp5Model) :=
  ∑ i, C (r^i.val) * v i

/-- Both checks below depend on the same pre-challenge tuple. -/
def pairBad (L : Finset (Fin n → Fp5Model[X])) (x : Fin (m+1) → Fp5Model)
    (w : Array GoldilocksExt5) (t s : Fin n → Fp5Model) (r : Fp5Model) : Prop :=
  ∃ v ∈ L,
    ((∃ i, base x (v i) ≠ t i) ∨ (∃ i, high m w (v i) ≠ s i)) ∧
    base x (mixPoly v r) = mix t r ∧ high m w (mixPoly v r) = mix s r

private theorem mismatch (a t : Fin n → Fp5Model) (r : Fp5Model)
    (ne : ∃ i, a i ≠ t i) (eq : mix a r = mix t r) :
    polyOfCoeffs (fun i => a i - t i) ≠ 0 ∧
      (polyOfCoeffs (fun i => a i - t i)).eval r = 0 := by
  obtain ⟨j,h⟩ := ne
  refine ⟨polyOfCoeffs_ne_zero_of_exists ⟨j,sub_ne_zero.mpr h⟩,?_⟩
  rw [polyOfCoeffs_eval, ← sub_eq_zero.mpr eq]
  rw [mix, mix, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fraction_pair (L : Finset (Fin n → Fp5Model[X])) (x : Fin (m+1) → Fp5Model)
    (w : Array GoldilocksExt5) (t s : Fin n → Fp5Model) :
    FractionLE (pairBad L x w t s)
      ((((n-1)*L.card : ℕ) : ℝ) / Fintype.card Fp5Model) := by
  let e (v : Fin n → Fp5Model[X]) :=
    if ∃ i, base x (v i) ≠ t i then fun i => base x (v i) - t i
    else fun i => high m w (v i) - s i
  apply (fractionLE_poly_roots_union L (fun v => polyOfCoeffs (e v)) (n-1)
    (fun _ _ => natDegree_polyOfCoeffs_le _)).mono_left
  rintro r ⟨v,hv,bad,eb,eh⟩
  refine ⟨v,hv,?_⟩
  rw [mixPoly, base_linear] at eb
  rw [mixPoly, high_linear] at eh
  dsimp only [e]
  split
  · next h => exact mismatch (fun i => base x (v i)) t r h eb
  · next h => exact mismatch (fun i => high m w (v i)) s r (bad.resolve_left h) eh

def peelBad (D : Finset Fp5Model) (d A : ℕ) (u : Fin n → Fp5Model → Fp5Model)
    (x : Fin (m+1) → Fp5Model) (w : Array GoldilocksExt5) (t s : Fin n → Fp5Model)
    (r : Fp5Model) : Prop :=
  colMcaBad D d A n u r ∨ pairBad (tupleJohnsonList D d A n u) x w t s r

theorem fraction_peel (D : Finset Fp5Model) (rc : WhirMCA.WhirRoundCert) (hrc : rc.QromOK)
    (hd : D.card = rc.cert.n) (u : Fin n → Fp5Model → Fp5Model)
    (x : Fin (m+1) → Fp5Model) (w : Array GoldilocksExt5) (t s : Fin n → Fp5Model) :
    FractionLE (peelBad D rc.cert.d rc.cert.thrLo u x w t s)
      (((rc.colMcaNum n + (n-1)*johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo : ℕ) : ℝ) /
       Fintype.card Fp5Model) := by
  have j : D.card * (rc.cert.d - 1) < rc.cert.thrLo ^ 2 := by rw [hd]; exact hrc.2.1
  obtain ⟨E,size,valid⟩ := whir_curve_mca_fp5 D rc.cert.d rc.cert.thrLo n j u
  rw [hd] at size
  have bad : FractionLE (colMcaBad D rc.cert.d rc.cert.thrLo n u)
      ((rc.colMcaNum n : ℝ) / Fintype.card Fp5Model) := by
    refine ⟨E,?_,?_⟩
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact_mod_cast size
    · rintro r ⟨P,hp,B,hB,hA,hagree,no⟩
      exact Classical.byContradiction (fun h => no (valid r h P hp B hB hA hagree))
  have lc := tupleJohnsonList_card_le j u
  rw [hd] at lc
  refine (bad.or (fraction_pair _ x w t s)).mono_right ?_
  rw [← add_div, Nat.cast_add]
  gcongr

def betaBad (L : Finset Fp5Model[X]) (x : Fin (m+1) → Fp5Model) (w : Array GoldilocksExt5)
    (a b β : Fp5Model) : Prop :=
  ∃ P ∈ L, (base x P ≠ a ∨ high m w P ≠ b) ∧ base x P + β * high m w P = a + β*b

theorem fraction_beta (L : Finset Fp5Model[X]) (x : Fin (m+1) → Fp5Model)
    (w : Array GoldilocksExt5) (a b : Fp5Model) :
    FractionLE (betaBad L x w a b) ((L.card : ℝ) / Fintype.card Fp5Model) := by
  let coeffs (P : Fp5Model[X]) := ![base x P - a,high m w P - b]
  have h := fractionLE_poly_roots_union L (fun P => polyOfCoeffs (coeffs P)) 1
    (fun _ _ => natDegree_polyOfCoeffs_le _)
  rw [one_mul] at h
  apply h.mono_left
  rintro β ⟨P,hP,bad,e⟩
  refine ⟨P,hP,polyOfCoeffs_ne_zero_of_exists ?_,?_⟩
  · rcases bad with h|h
    · exact ⟨0,sub_ne_zero.mpr h⟩
    · exact ⟨1,sub_ne_zero.mpr h⟩
  · rw [polyOfCoeffs_eval, Fin.sum_univ_two]
    simp only [coeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one]
    linear_combination e

/-- All OOD point and answer pairs are inputs to this predicate prior
to the draw of ξ. No assertion of freshness for the two points is needed. -/
def xiBad (L : Finset Fp5Model[X]) (x : Fin (m+1) → Fp5Model) (w : Array GoldilocksExt5)
    (a b β z₀ y₀ z₁ y₁ ξ : Fp5Model) : Prop :=
  ∃ P ∈ L, ((base x P + β * high m w P ≠ a + β*b) ∨ P.eval z₀ ≠ y₀ ∨ P.eval z₁ ≠ y₁) ∧
    base x P + β * high m w P + ξ * P.eval z₀ + ξ^2 * P.eval z₁ =
      a + β*b + ξ*y₀ + ξ^2*y₁

theorem fraction_xi (L : Finset Fp5Model[X]) (x : Fin (m+1) → Fp5Model)
    (w : Array GoldilocksExt5) (a b β z₀ y₀ z₁ y₁ : Fp5Model) :
    FractionLE (xiBad L x w a b β z₀ y₀ z₁ y₁)
      (((2 * L.card : ℕ) : ℝ) / Fintype.card Fp5Model) := by
  let coeffs (P : Fp5Model[X]) :=
    ![(base x P + β * high m w P) - (a + β*b),P.eval z₀ - y₀,P.eval z₁ - y₁]
  apply (fractionLE_poly_roots_union L (fun P => polyOfCoeffs (coeffs P)) 2
    (fun _ _ => natDegree_polyOfCoeffs_le _)).mono_left
  rintro ξ ⟨P,hP,bad,e⟩
  refine ⟨P,hP,polyOfCoeffs_ne_zero_of_exists ?_,?_⟩
  · rcases bad with h|h|h
    · exact ⟨0,sub_ne_zero.mpr h⟩
    · exact ⟨1,sub_ne_zero.mpr h⟩
    · exact ⟨2,sub_ne_zero.mpr h⟩
  · rw [polyOfCoeffs_eval, Fin.sum_univ_three]
    simp [coeffs]
    linear_combination e

/-- Pull the ordinary and sparse constraints apart simultaneously,
keeping the same set of agreeing positions and same polynomial tuple. -/
theorem peel {D B : Finset Fp5Model} {d A : ℕ} {u : Fin n → Fp5Model → Fp5Model}
    {x : Fin (m+1) → Fp5Model} {w : Array GoldilocksExt5} {t s : Fin n → Fp5Model}
    {r : Fp5Model} {P : Fp5Model[X]} (hd : d ≤ A) (hB : B ⊆ D) (hA : A ≤ B.card)
    (hp : P.degree < d) (agree : ∀ z ∈ B, (∑ i, r^i.val * u i z) = P.eval z)
    (eb : base x P = mix t r) (eh : high m w P = mix s r)
    (clean : ¬peelBad D d A u x w t s r) :
    ∃ v : Fin n → Fp5Model[X], (∀ i, (v i).degree < d) ∧
      (∀ i, ∀ z ∈ B, u i z = (v i).eval z) ∧ P = mixPoly v r ∧
      (∀ i, base x (v i) = t i) ∧ (∀ i, high m w (v i) = s i) := by
  have fits : ∃ v : Fin n → Fp5Model[X], (∀ i, (v i).degree < d) ∧
      (∀ i, ∀ z ∈ B, u i z = (v i).eval z) := by
    by_contra no
    exact clean (.inl ⟨P,hp,B,hB,hA,agree,no⟩)
  obtain ⟨v,dv,av⟩ := fits
  have mem : v ∈ tupleJohnsonList D d A n u :=
    mem_tupleJohnsonList.mpr ⟨dv,hA.trans (Finset.card_le_card fun z hz =>
      Finset.mem_filter.mpr ⟨hB hz,fun i => av i z hz⟩)⟩
  have eq : P = mixPoly v r := by
    refine poly_eq_of_agree_on_finset hp ?_ (hd.trans hA) ?_
    · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      exact fun i _ => degree_C_mul_lt (dv i)
    · intro z hz
      rw [← agree z hz, mixPoly, ← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [av i z hz]
  rw [eq] at eb eh
  refine ⟨v,dv,av,eq,fun i => ?_,fun i => ?_⟩
  · exact Classical.byContradiction fun h => clean (.inr ⟨v,mem,.inl ⟨i,h⟩,eb,eh⟩)
  · exact Classical.byContradiction fun h => clean (.inr ⟨v,mem,.inr ⟨i,h⟩,eb,eh⟩)

end Cryptix.CertiAkita.BlindedHop.Weighted

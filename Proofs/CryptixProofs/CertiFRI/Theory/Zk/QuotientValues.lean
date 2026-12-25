import CryptixProofs.CertiFRI.Theory.Zk.CoordPoly

/-!
# The quotient's coordinate values at the opened points

The hiding prover commits the quotient `Q ∈ K[X]` of a circuit, where `Q * Den = Num(f, f(g X))`
for the blinded base-field columns `f`, as its coordinate polynomials `coordPoly e j Q` (one
base-field column per coordinate of `K` along a basis `e`). Its opened slices reveal the values
of these coordinates at `ζ ∈ K` and at the query points `x ∈ F`. This file shows that both are
functions of the opened values of the columns:

* at a base point `x` with `Den(x) ≠ 0`, `coordPoly e j Q` takes the `j`-th coordinate of
  `Num(x, f(x), f(g x)) / Den(x)` (`eval_coordPoly_quot`), which reads `f` at `x` and `g x` only;
* at `ζ` (with `Den(ζ) ≠ 0`), it takes the value of `coordPoly e j (Num(f̃) * a)` for any base
  polynomials `f̃` with the values of `f` at `ζ` and `g ζ`, where `a * Den ≡ 1` modulo the minimal
  polynomial of `ζ` (`aeval_coordPoly_quot_eq`).

`numPoly g Num f` is `Num` evaluated at the columns and their shifts `f(g X)`, `Num` being a
polynomial expression (an `MvPolynomial` over `K[X]`, whose coefficients may carry selectors and
public columns) in the current and next values.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial Module
open scoped BigOperators

section QuotientValues

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The constraint numerator evaluated at the columns `f` (variables `inl i`) and their shifts
`f(g X)` (variables `inr i`). -/
noncomputable def numPoly {w : ℕ} (g : F) (Num : MvPolynomial (Fin w ⊕ Fin w) K[X])
    (f : Fin w → F[X]) : K[X] :=
  MvPolynomial.eval (Sum.elim (fun i => (f i).map (algebraMap F K))
    (fun i => ((f i).map (algebraMap F K)).comp (C (algebraMap F K g) * X))) Num

/-- The value of the numerator at a base point `x`, from the values of the columns at `x` and
`g x`. -/
noncomputable def numAt {w : ℕ} (Num : MvPolynomial (Fin w ⊕ Fin w) K[X]) (x : F)
    (cur nxt : Fin w → F) : K :=
  MvPolynomial.eval₂ (evalRingHom (algebraMap F K x))
    (Sum.elim (fun i => algebraMap F K (cur i)) (fun i => algebraMap F K (nxt i))) Num

theorem eval_numPoly {w : ℕ} (g : F) (Num : MvPolynomial (Fin w ⊕ Fin w) K[X])
    (f : Fin w → F[X]) (x : F) :
    (numPoly g Num f).eval (algebraMap F K x) =
      numAt Num x (fun i => (f i).eval x) (fun i => (f i).eval (g * x)) := by
  rw [numPoly, numAt, ← coe_evalRingHom, MvPolynomial.eval₂_comp]
  congr 1
  funext s
  cases s with
  | inl i =>
    simp only [Function.comp_apply, Sum.elim_inl, coe_evalRingHom, eval_map_algebraMap,
      aeval_algebraMap_apply, coe_aeval_eq_eval]
  | inr i =>
    simp only [Function.comp_apply, Sum.elim_inr, coe_evalRingHom, eval_comp, eval_mul,
      eval_C, eval_X, eval_map_algebraMap, ← map_mul, aeval_algebraMap_apply,
      coe_aeval_eq_eval]

/-- At a base point the coordinate polynomials of the quotient take the coordinates of
`Num(x, f(x), f(g x)) / Den(x)`. -/
theorem eval_coordPoly_quot {ι : Type*} [Fintype ι] (e : Basis ι F K) {w : ℕ} (g : F)
    (Num : MvPolynomial (Fin w ⊕ Fin w) K[X]) (f : Fin w → F[X]) {Den : F[X]} {Q : K[X]}
    (hQ : Q * Den.map (algebraMap F K) = numPoly g Num f) {x : F} (hx : Den.eval x ≠ 0)
    (j : ι) :
    (coordPoly e j Q).eval x =
      e.repr (numAt Num x (fun i => (f i).eval x) (fun i => (f i).eval (g * x)) *
        (algebraMap F K (Den.eval x))⁻¹) j := by
  rw [eval_coordPoly, ← eval_numPoly, ← hQ, eval_mul, eval_map_algebraMap,
    aeval_algebraMap_apply, coe_aeval_eq_eval, mul_inv_cancel_right₀]
  exact (_root_.map_ne_zero _).mpr hx

open Classical in
/-- An inverse of `Den` modulo the minimal polynomial of `ζ` (zero if there is none). -/
noncomputable def denInv (ζ : K) (Den : F[X]) : F[X] :=
  if h : IsCoprime Den (minpoly F ζ) then h.choose else 0

theorem denInv_spec {ζ : K} {Den : F[X]} (h : IsCoprime Den (minpoly F ζ)) :
    ∃ b, denInv ζ Den * Den + b * minpoly F ζ = 1 := by
  rw [denInv, dite_eq_left h]
  exact h.choose_spec

/-- **The quotient's coordinates at `ζ` are determined by the openings at `ζ` and `g ζ`.** For
base polynomials `f'` with the values of `f` at `ζ` and `g * ζ`, the coordinate polynomials of
the quotient and of `Num(f') * denInv` take equal values at `ζ`. -/
theorem aeval_coordPoly_quot_eq [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    (e : Basis ι F K) {w : ℕ} {g : F} {Num : MvPolynomial (Fin w ⊕ Fin w) K[X]}
    {f f' : Fin w → F[X]} {Den : F[X]} {Q : K[X]} {ζ : K}
    (hQ : Q * Den.map (algebraMap F K) = numPoly g Num f) (hDen : aeval ζ Den ≠ 0)
    (hζ : ∀ i, aeval ζ (f i) = aeval ζ (f' i))
    (hgζ : ∀ i, aeval (algebraMap F K g * ζ) (f i) = aeval (algebraMap F K g * ζ) (f' i))
    (j : ι) :
    aeval ζ (coordPoly e j Q) =
      aeval ζ (coordPoly e j (numPoly g Num f' * (denInv ζ Den).map (algebraMap F K))) := by
  have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have hcop : IsCoprime Den (minpoly F ζ) := by
    refine ((minpoly.irreducible hint).coprime_iff_not_dvd.mpr fun hd => hDen ?_).symm
    obtain ⟨c, rfl⟩ := hd
    simp [minpoly.aeval]
  obtain ⟨b, hb⟩ := denInv_spec hcop
  refine aeval_coordPoly_eq_of_dvd e hDen ?_ j
  set mK := (minpoly F ζ).map (algebraMap F K)
  have hnum : mK ∣ numPoly g Num f - numPoly g Num f' := by
    refine dvd_eval_sub_eval Num fun s => ?_
    cases s with
    | inl i => exact minpoly_map_dvd_of_aeval_eq (hζ i)
    | inr i => exact minpoly_map_dvd_comp_of_aeval_eq (hgζ i)
  have hbK := congrArg (Polynomial.map (algebraMap F K)) hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hbK
  have : (Q - numPoly g Num f' * (denInv ζ Den).map (algebraMap F K)) *
      Den.map (algebraMap F K) =
      (numPoly g Num f - numPoly g Num f') + numPoly g Num f' * b.map (algebraMap F K) * mK := by
    have ha : (denInv ζ Den).map (algebraMap F K) * Den.map (algebraMap F K) =
        1 - b.map (algebraMap F K) * mK := by
      rw [← hbK]
      ring
    rw [sub_mul, hQ, mul_assoc, ha]
    ring
  rw [this]
  exact dvd_add hnum (dvd_mul_left _ _)

end QuotientValues

end Cryptix.CertiFRI.Zk

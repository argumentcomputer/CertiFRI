import CryptixProofs.CertiAkita.WeightedStepsStable
import CryptixProofs.CertiAkita.WeightedRecorderLinkBound

/-!
# A single compressed-oracle bound for setup and the first three updates

The setup tests use absorption numbers 1 and 2. The next three tests
use numbers 3, 4 and 5. Their disjoint keys allow the same per-key
budget and the same changing-database bound as the setup tests alone.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Steps

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

private theorem excludes_setup {scope : Scope} {D : Table} {x : WhirQromX}
    {p : Start × StepTarget} (key : current scope D x = some p) (y : WhirQromY) :
    ¬mark scope D x y := by
  obtain ⟨i,raw,_⟩ := Option.bind_eq_some_iff.mp key
  obtain ⟨⟨r,s,b⟩,read,raw⟩ := Option.bind_eq_some_iff.mp raw
  dsimp only at raw
  split at raw
  · next range =>
    have one : r ≠ 1 := fun h => by rw [h] at range; absurd range.1; decide
    have two : r ≠ 2 := fun h => by rw [h] at range; absurd range.1; decide
    unfold mark
    rw [read]
    dsimp only
    rw [ite_eq_right one,ite_eq_right two]
    exact id
  · cases raw

theorem step_rate (scope : Scope) (D : Table) (x : WhirQromX) :
    FractionLE (marked scope D x) (1/(2:ℝ)^313) := by
  cases h : current scope D x with
  | none =>
    refine (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1/2^313)).mono_left ?_
    rintro _ ⟨_,_,e,_⟩
    rw [h] at e
    cases e
  | some pair =>
    obtain ⟨base,t⟩ := pair
    apply (t.rate base.active base.rho.toModel base.gamma.toModel).mono_left
    rintro y ⟨b,v,e,bad⟩
    cases h.symm.trans e
    exact bad

theorem joint_rate (scope : Scope) (D : Table) (x : WhirQromX) :
    FractionLE (joint scope D x) (((3:ℝ)/4) / 2^259) := by
  cases h : current scope D x with
  | none =>
    apply (mark_rate scope D x).mono_left
    rintro y (bad|⟨_,_,e,_⟩)
    · exact bad
    · rw [h] at e
      cases e
  | some pair =>
    have sub : 1/(2:ℝ)^313 ≤ ((3:ℝ)/4)/2^259 := by
      rw [show (2:ℝ)^313 = 2^54 * 2^259 by rw [←pow_add],←div_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact ((step_rate scope D x).mono_right sub).mono_left fun y bad =>
      bad.resolve_left (excludes_setup h y)

set_option exponentiation.threshold 512 in
private theorem budget (N : ℕ) (h : N ≤ 2^128) :
    (65/64 : ℝ) * 8 * (N:ℝ)^2 * (((3:ℝ)/4)/2^259) +
      65 * 180 * (N:ℝ)^3 / Fintype.card Digest64 ≤
      (49/64 : ℝ) * ((N:ℝ)/2^128)^2 := by
  have bound : (N:ℝ) ≤ 2^128 := by exact_mod_cast h
  have nn := sq_nonneg (N:ℝ)
  have cube : (N:ℝ)^3 ≤ (N:ℝ)^2 * 2^128 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left bound nn
  rw [card_digest64,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  generalize (N:ℝ)^2 = t at nn cube ⊢
  generalize (N:ℝ)^3 = u at cube ⊢
  norm_num at cube ⊢
  linarith

variable {W : Type*} (scope : Scope) (input : Adv W → Input) [Fintype W]
  {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ)

/-- Includes primary digest collisions and all five key predicates in
the actual final database. The recording cost is separate. -/
theorem joint_error (hN : Q+Nv ≤ 2^128) :
    measProb (fun st => Trouble (joint scope) st.2) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (49/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  unfold experiment
  rw [Cryptix.CertiWHIR.Qrom.measProb_db_liftAdv (isUnitary_verFinalOfComp whirX0 Nv)
    (Trouble (joint scope))]
  exact (progress (stable_joint scope) (by positivity : (0:ℝ) ≤ (3/4)/2^259)
    (joint_rate scope) (isUnitary_permOracleV whirOpY)
    (verCOAlg (programOf input) whirOpY whirX0 whirY0 hAdvU hψ Q Nv)
    (fun _ => rfl) (Q+Nv)).trans (budget (Q+Nv) hN)

end Cryptix.CertiAkita.BlindedHop.Weighted.Steps

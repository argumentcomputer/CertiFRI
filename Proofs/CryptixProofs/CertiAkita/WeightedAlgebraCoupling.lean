import CryptixProofs.CertiAkita.WeightedAlgebraScan

/-!
# The first and second weighted WHIR setup buffers

The first challenge triplet shares a 192-word stream with both OOD
points. To bound the third draw, condition on each possible cursor
position and reconstruct both earlier field elements from the consumed
prefix. This incurs at most 192 times the one-draw β term. The separate
OOD combiner ξ has a new buffer after absorbing the claimed values.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open Cryptix.CertiFRI.Qrom
open scoped Classical



private def Agree (ws ys : Stream) (n : ℕ) : Prop :=
  ∀ i : Fin 192, i.val < n → ws i = ys i

private theorem Agree.mono {ws ys : Stream} {n m : ℕ}
    (h : Agree ws ys n) (le : m ≤ n) : Agree ws ys m :=
  fun i hi => h i (hi.trans_le le)

private theorem base_history (ws : Stream) {fuel p n : ℕ} {x : Goldilocks}
    (run : xofScanBase ws p fuel = some (n,x)) :
    p < n ∧ n ≤ 192 ∧ ∀ ys, Agree ws ys n → xofScanBase ys p fuel = some (n,x) := by
  induction fuel generalizing p with
  | zero => cases run
  | succ fuel ih =>
    rw [xofScanBase] at run
    split at run
    · next h =>
      cases e : Goldilocks.ofCanonical? (ws ⟨p,h⟩) with
      | some y =>
        rw [e] at run
        cases run
        refine ⟨by omega,by omega,fun ys he => ?_⟩
        rw [xofScanBase,dite_eq_left h,← he ⟨p,h⟩ (Nat.lt_succ_self _),e]
      | none =>
        rw [e] at run
        obtain ⟨hp,hn,e'⟩ := ih run
        refine ⟨by omega,hn,fun ys he => ?_⟩
        rw [xofScanBase,dite_eq_left h,← he ⟨p,h⟩ (by dsimp;omega),e]
        exact e' ys he
    · cases run

theorem ext_history (ws : Stream) {p n : ℕ} {x : GoldilocksExt5}
    (run : xofScanExt5 ws p = some (n,x)) :
    p < n ∧ n ≤ 192 ∧ ∀ ys, (∀ i : Fin 192, i.val < n → ws i = ys i) →
      xofScanExt5 ys p = some (n,x) := by
  unfold xofScanExt5 at run
  obtain ⟨⟨p₁,_⟩,a,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p₂,_⟩,b,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p₃,_⟩,c,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p₄,_⟩,d,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p₅,_⟩,e,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨ha,_,aa⟩ := base_history ws a
  obtain ⟨hb,_,bb⟩ := base_history ws b
  obtain ⟨hc,_,cc⟩ := base_history ws c
  obtain ⟨hd,_,dd⟩ := base_history ws d
  obtain ⟨he,le,ee⟩ := base_history ws e
  refine ⟨by omega,le,fun ys h => ?_⟩
  exact xofScanExt5_of_steps (aa ys (Agree.mono h (by omega))) (bb ys (Agree.mono h (by omega)))
    (cc ys (Agree.mono h (by omega))) (dd ys (Agree.mono h (by omega))) (ee ys h)

private def fromPrefix (p : Fin 192) (pr : Fin p.val → UInt64) : Stream :=
  fun i => if h : i.val < p.val then pr ⟨i.val,h⟩ else 0

private def prefixPair (p : Fin 192) (pr : Fin p.val → UInt64) : Fp5Model × Fp5Model :=
  match xofScanTwoExt5 (fromPrefix p pr) 0 with
  | none => (0,0)
  | some (_,r,g) => (r.toModel,g.toModel)

private theorem prefixPair_eq (ws : Stream) {p : Fin 192} {j : ℕ} {r g : GoldilocksExt5}
    (hr : xofScanExt5 ws 0 = some (j,r)) (hg : xofScanExt5 ws j = some (p.val,g)) :
    prefixPair p (fun i => ws ⟨i.val,by omega⟩) = (r.toModel,g.toModel) := by
  let pr := fun i : Fin p.val => ws ⟨i.val,by omega⟩
  have eq : Agree ws (fromPrefix p pr) p.val := fun i hi => by simp [fromPrefix,pr,hi]
  have h := ext_history ws hg
  have e := xofScanTwoExt5_of_steps ((ext_history ws hr).2.2 _ (eq.mono h.1.le)) (h.2.2 _ eq)
  unfold prefixPair
  rw [e]

def wordsOf (y : WhirQromY) : Stream := xofWords (fun i : Fin 24 => y i.succ)

namespace Instance

variable (s : Instance)

def badFirst (y : WhirQromY) : Prop :=
  match scanFive (wordsOf y) with
  | none => True
  | some (_,ρ,γ,β,_,_) => s.badRho ρ.toModel ∨ s.badGamma ρ.toModel γ.toModel ∨
      s.badBeta ρ.toModel γ.toModel β.toModel

def badSecond (ρ γ β z₀ y₀ z₁ y₁ : Fp5Model) (y : WhirQromY) : Prop :=
  match xofScanExt5 (wordsOf y) 0 with
  | none => True
  | some (_,ξ) => s.badXi ρ γ β z₀ y₀ z₁ y₁ ξ.toModel

private def badAt (p : Fin 192) (ws : Stream) : Prop :=
  ∃ t b, xofScanExt5 ws p.val = some (t,b) ∧
    let pair := prefixPair p (fun i => ws ⟨i.val,by omega⟩)
    s.badBeta pair.1 pair.2 b.toModel

private theorem beta_hit :
    FractionLE (fun ws => ∃ p, s.badAt p ws) (192 * rate listBound) := by
  have h : ∀ p : Fin 192, FractionLE (s.badAt p) (rate listBound) := fun p =>
    fractionLE_xofScanExt5_cond p.val (by omega)
      (fun pr => s.badBeta (prefixPair p pr).1 (prefixPair p pr).2)
      (fun _ => s.beta_rate _ _)
  exact (fractionLE_fin_exists h).mono_right (by rw [Nat.cast_ofNat])

theorem first_raw : FractionLE s.badFirst
    ((rate (charge 2) + rate (charge 20) + 10 / (2:ℝ)^384) +
      192 * rate listBound + 2^36/(2:ℝ)^384) := by
  have h₁ := fractionLE_xofScanTwoExt5_hitOrNone s.rho_rate s.gamma_rate
  have h := fractionLE_equiv whirQromYPowEquiv
    (fractionLE_proj_snd ((h₁.or s.beta_hit).or scanFive_failure))
  apply h.mono_left
  intro y hy
  let ws := wordsOf y
  change ((match xofScanTwoExt5 ws 0 with
    | none => True
    | some (_,ρ,γ) => s.badRho ρ.toModel ∨ s.badGamma ρ.toModel γ.toModel) ∨
    ∃ p, s.badAt p ws) ∨ scanFive ws = none
  unfold badFirst at hy
  cases run : scanFive ws with
  | none => exact .inr rfl
  | some vals =>
    left
    rw [show scanFive (wordsOf y) = some vals from run] at hy
    unfold scanFive at run
    obtain ⟨⟨j,r⟩,hr,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨k,g⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨l,b⟩,hb,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    rw [xofScanTwoExt5_of_steps hr hg]
    rcases hy with h|h|h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · have lk := ext_history ws hb
      let p : Fin 192 := ⟨k,lk.1.trans_le lk.2.1⟩
      refine .inr ⟨p,l,b,hb,?_⟩
      dsimp only
      rw [prefixPair_eq ws (p := p) hr hg]
      exact h

set_option exponentiation.threshold 400 in
theorem first_rate : FractionLE s.badFirst (((3 : ℝ)/4)/2^259) := by
  refine s.first_raw.mono_right ?_
  unfold rate
  rw [Fp5Model.card_fp5Model,costs.2.2.2.1,costs.2.2.2.2.1,costs.2.2.2.2.2]
  norm_num [Goldilocks.order]

set_option exponentiation.threshold 400 in
theorem second_rate (ρ γ β z₀ y₀ z₁ y₁ : Fp5Model) :
    FractionLE (s.badSecond ρ γ β z₀ y₀ z₁ y₁) (1/(2:ℝ)^313) := by
  refine (fractionLE_whirQromY_abs_ext5 (s.xi_rate ρ γ β z₀ y₀ z₁ y₁)).mono_right ?_
  unfold rate
  rw [Fp5Model.card_fp5Model,costs.2.2.2.1]
  norm_num [Goldilocks.order]

end Instance

end Cryptix.CertiAkita.BlindedHop.Weighted

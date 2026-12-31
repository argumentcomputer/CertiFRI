import CryptixProofs.CertiAkita.WeightedAlgebraBounds

/-!
# M22 first-round functional checks

The degree, agreement threshold, domain and list bound all come from
the pinned certificate. These are one-draw estimates. The coupling to
sequential word sampling is separate.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open scoped Classical


def rc := (context #[] #[]).rcAt 0
def listBound := johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo
def charge (n : ℕ) := rc.colMcaNum n + (n-1)*listBound

def dom := cosetDom0 27 24

theorem dom_size : dom.card = rc.cert.n :=
  (context_ok #[] #[]).domAt_card (k := 0) (by decide)

theorem costs : rc.cert.n = 134217728 ∧ rc.cert.d = 8388608 ∧ rc.cert.thrLo = 36318558 ∧
    listBound = 19 ∧ charge 2 = 81182319142498740 ∧ charge 20 = 1542464063707476060 := by
  decide +kernel

/-- Data needed before sampling ρ. The last column is the extracted
mask polynomial. The 20 ordinary and 20 sparse claims stay separate. -/
structure Instance where
  x : Fin 23 → Fp5Model
  w : Array GoldilocksExt5
  cols : Fin 20 → Fp5Model → Fp5Model
  maskCol : Fp5Model → Fp5Model
  ordinary : Fin 20 → Fp5Model
  dots : Fin 20 → Fp5Model
  mask : Fp5Model
  maskDot : Fp5Model

def fromDb (db : WhirQromX → Option WhirQromY) (root : Digest64)
    (point targets : Array GoldilocksExt5) (em : ExtraMaskOpening) (mask : GoldilocksExt5) :
    Instance :=
  ⟨Qrom.arrayToFinExt5 23 (point.push em.msbCoord),em.msbWeights,
    dbExtractZkCols db cert.params root,dbExtractZkMaskCol db cert.params root,
    Qrom.arrayToFinExt5 20 targets,Qrom.arrayToFinExt5 20 em.rDots,
    mask.toModel,em.maskEval.toModel⟩

namespace Instance

variable (s : Instance)

def ordinaryTarget (ρ γ : Fp5Model) :=
  mix (zkShiftTargets s.ordinary s.mask ρ) γ

def highTarget (ρ γ : Fp5Model) :=
  mix (zkShiftTargets s.dots s.maskDot ρ) γ

def word (ρ γ z : Fp5Model) := (∑ i, γ^i.val * s.cols i z) + ρ * s.maskCol z

theorem word_shift (ρ γ z : Fp5Model) :
    (∑ i, γ^i.val * zkShiftCols s.cols s.maskCol ρ i z) = s.word ρ γ z :=
  zkShift_sum_eq (fun i => s.cols i z) (s.maskCol z) γ ρ

def candidates (ρ γ : Fp5Model) :=
  singleJohnsonList dom rc.cert.d rc.cert.thrLo (s.word ρ γ)

theorem candidate_size (ρ γ : Fp5Model) : (s.candidates ρ γ).card ≤ listBound := by
  have h : dom.card * (rc.cert.d-1) < rc.cert.thrLo^2 := by
    rw [dom_size]; exact (context_ok #[] #[]).step0Ok259.1.2.1
  have h' := singleJohnsonList_card_le h (s.word ρ γ)
  rw [dom_size] at h'
  exact h'

def badRho : Fp5Model → Prop :=
  peelBad dom rc.cert.d rc.cert.thrLo ![s.cols 0,s.maskCol] s.x s.w
    ![s.ordinary 0,s.mask] ![s.dots 0,s.maskDot]

def badGamma (ρ : Fp5Model) : Fp5Model → Prop :=
  peelBad dom rc.cert.d rc.cert.thrLo (zkShiftCols s.cols s.maskCol ρ) s.x s.w
    (zkShiftTargets s.ordinary s.mask ρ) (zkShiftTargets s.dots s.maskDot ρ)

def badBeta (ρ γ : Fp5Model) : Fp5Model → Prop :=
  betaBad (s.candidates ρ γ) s.x s.w (s.ordinaryTarget ρ γ) (s.highTarget ρ γ)

def badXi (ρ γ β z₀ y₀ z₁ y₁ : Fp5Model) : Fp5Model → Prop :=
  xiBad (s.candidates ρ γ) s.x s.w (s.ordinaryTarget ρ γ) (s.highTarget ρ γ) β z₀ y₀ z₁ y₁

def rate (k : ℕ) : ℝ := (k : ℝ) / Fintype.card Fp5Model

theorem rho_rate : FractionLE s.badRho (rate (charge 2)) :=
  fraction_peel dom rc (context_ok #[] #[]).step0Ok259.1 dom_size _ _ _ _ _

theorem gamma_rate (ρ : Fp5Model) : FractionLE (s.badGamma ρ) (rate (charge 20)) :=
  fraction_peel dom rc (context_ok #[] #[]).step0Ok259.1 dom_size _ _ _ _ _

theorem beta_rate (ρ γ : Fp5Model) : FractionLE (s.badBeta ρ γ) (rate listBound) := by
  refine (fraction_beta (s.candidates ρ γ) s.x s.w _ _).mono_right ?_
  unfold rate
  gcongr
  exact s.candidate_size ρ γ

theorem xi_rate (ρ γ β z₀ y₀ z₁ y₁ : Fp5Model) :
    FractionLE (s.badXi ρ γ β z₀ y₀ z₁ y₁) (rate (2*listBound)) := by
  refine (fraction_xi (s.candidates ρ γ) s.x s.w _ _ β z₀ y₀ z₁ y₁).mono_right ?_
  unfold rate
  gcongr
  exact s.candidate_size ρ γ

set_option exponentiation.threshold 320 in
/-- Arithmetic only. Each rate is conditional on all the preceding
values passed to its lemma, including the two OOD pairs for ξ. -/
theorem rate_sum : rate (charge 2) + rate (charge 20) + rate listBound + rate (2*listBound) ≤
    ((3 : ℝ)/4)/2^259 := by
  unfold rate
  rw [Fp5Model.card_fp5Model, costs.2.2.2.1, costs.2.2.2.2.1, costs.2.2.2.2.2]
  norm_num [Goldilocks.order]

/-- Columns and the mask agree on a common set of evaluation positions.
Each also satisfies its ordinary and sparse opening equation. -/
def ValidOn (B : Finset Fp5Model) : Prop :=
  ∃ (v : Fin 20 → Fp5Model[X]) (g : Fp5Model[X]),
    (∀ i, (v i).degree < rc.cert.d) ∧ g.degree < rc.cert.d ∧
    (∀ i, ∀ z ∈ B, s.cols i z = (v i).eval z) ∧
    (∀ z ∈ B, s.maskCol z = g.eval z) ∧
    (∀ i, base s.x (v i) = s.ordinary i) ∧ base s.x g = s.mask ∧
    (∀ i, high 22 s.w (v i) = s.dots i) ∧ high 22 s.w g = s.maskDot

private theorem mix_pair (t : Fin 20 → Fp5Model) (a ρ : Fp5Model) :
    zkShiftTargets t a ρ 0 = mix ![t 0,a] ρ := by
  simp [zkShiftTargets,mix,Fin.sum_univ_two]

theorem peel_both {ρ γ : Fp5Model} {P : Fp5Model[X]} {B : Finset Fp5Model}
    (hb : B ⊆ dom) (ha : rc.cert.thrLo ≤ B.card) (hp : P.degree < rc.cert.d)
    (agree : ∀ z ∈ B, s.word ρ γ z = P.eval z)
    (first : base s.x P = s.ordinaryTarget ρ γ) (second : high 22 s.w P = s.highTarget ρ γ)
    (hr : ¬s.badRho ρ) (hg : ¬s.badGamma ρ γ) : s.ValidOn B := by
  have hd : rc.cert.d ≤ rc.cert.thrLo := by decide +kernel
  obtain ⟨v,dv,av,_,bv,ev⟩ := peel hd hb ha hp
    (fun z hz => (s.word_shift ρ γ z).trans (agree z hz)) first second hg
  have head : ∀ z ∈ B,
      (∑ i : Fin 2, ρ^i.val * ![s.cols 0,s.maskCol] i z) = (v 0).eval z := by
    intro z hz
    simpa [Fin.sum_univ_two,zkShiftCols] using av 0 z hz
  obtain ⟨u,du,au,_,bu,eu⟩ := peel hd hb ha (dv 0) head
    ((bv 0).trans (mix_pair ..)) ((ev 0).trans (mix_pair ..)) hr
  refine ⟨fun i => if i = 0 then u 0 else v i,u 1,?_,du 1,?_,au 1,?_,bu 1,?_,eu 1⟩
  · intro i; dsimp only; split
    · exact du 0
    · exact dv i
  · intro i z hz; dsimp only; split
    · next h => subst i; exact au 0 z hz
    · next h => simpa [zkShiftCols,show i.val ≠ 0 from fun e => h (Fin.ext e)] using av i z hz
  · intro i; dsimp only; split
    · next h => subst i; exact bu 0
    · next h => simpa [zkShiftTargets,show i.val ≠ 0 from fun e => h (Fin.ext e)] using bv i
  · intro i; dsimp only; split
    · next h => subst i; exact eu 0
    · next h => simpa [zkShiftTargets,show i.val ≠ 0 from fun e => h (Fin.ext e)] using ev i

attribute [local irreducible] rc dom

theorem recover {ρ γ β z₀ y₀ z₁ y₁ ξ : Fp5Model} {P : Fp5Model[X]} {B : Finset Fp5Model}
    (hw : s.w.size ≤ 2^22) (hb : B ⊆ dom) (ha : rc.cert.thrLo ≤ B.card)
    (hp : P.degree < rc.cert.d) (agree : ∀ z ∈ B, s.word ρ γ z = P.eval z)
    (trueClaim : whirClaimSum (initialWeight s.x s.w β ξ z₀ z₁) (polyTable 23 P) =
      s.ordinaryTarget ρ γ + β*s.highTarget ρ γ + ξ*y₀ + ξ^2*y₁)
    (hr : ¬s.badRho ρ) (hg : ¬s.badGamma ρ γ) (hb' : ¬s.badBeta ρ γ β)
    (hx : ¬s.badXi ρ γ β z₀ y₀ z₁ y₁ ξ) :
    s.ValidOn B ∧ P.eval z₀ = y₀ ∧ P.eval z₁ = y₁ := by
  have mem : P ∈ s.candidates ρ γ := by
    rw [candidates, mem_singleJohnsonList]
    exact ⟨hp,ha.trans (Finset.card_le_card fun z hz => Finset.mem_filter.mpr ⟨hb hz,agree z hz⟩)⟩
  have deg : P.degree < (2^(22+1) : ℕ) := by rw [costs.2.1] at hp; exact hp
  rw [initial_dot _ _ hw _ _ _ _ P deg] at trueClaim
  have first : base s.x P + β * high 22 s.w P = s.ordinaryTarget ρ γ + β*s.highTarget ρ γ :=
    Classical.byContradiction fun e => hx ⟨P,mem,.inl e,trueClaim⟩
  refine ⟨s.peel_both hb ha hp agree ?_ ?_ hr hg,?_,?_⟩
  · exact Classical.byContradiction fun e => hb' ⟨P,mem,.inl e,first⟩
  · exact Classical.byContradiction fun e => hb' ⟨P,mem,.inr e,first⟩
  · exact Classical.byContradiction fun e => hx ⟨P,mem,.inr (.inl e),trueClaim⟩
  · exact Classical.byContradiction fun e => hx ⟨P,mem,.inr (.inr e),trueClaim⟩

end Instance

end Cryptix.CertiAkita.BlindedHop.Weighted

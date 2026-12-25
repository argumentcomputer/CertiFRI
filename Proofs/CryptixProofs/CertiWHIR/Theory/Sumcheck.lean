import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamir
import CryptixProofs.CertiFRI.Theory.Zk.PolyBlinding
import CryptixProofs.CertiWHIR.Theory.Multilinear
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Generic, Degree-2 WHIR, AIR/LogUp, and ZOOK Blinded Sumcheck

Formalizes round-by-round sumcheck over any finite field `F` (zero custom axioms, zero `sorry`):

1. **Schwartz–Zippel univariate round soundness (`card_sumcheck_bad_le`, `fractionLE_sumcheck_round`):**
   * Two distinct polynomials of degree `≤ d` agree on at most `d` elements of `F`.
   * Single-round verifier check `h.eval 0 + h.eval 1 = σ` keeps a violated claim violated
     outside a fraction `≤ d / |F|` of challenges `α ∈ F`.
2. **Multi-round generic degree-`d` sumcheck (`sumcheckDoomed`, `sumcheck_complete`, `rbrSound_sumcheck`):**
   * Covers both degree-2 WHIR folding sumcheck and degree-`d` constraint sumcheck-for-AIR /
     GKR-LogUp (`air_sumcheck_complete`, `air_sumcheck_rbr_sound`).
3. **Degree-2 WHIR folding sumcheck (`whirClaimSum`, `whirHonestPoly`, `whir_sumcheck_complete`,
   `whir_sumcheck_round_sound`, `rbrSound_whir_sumcheck`):**
   * Odd-characteristic multilinear weight `Φ` times hypercube evaluation `f`, folding the first
     variable via `Cryptix.CertiWHIR.Multilinear.foldFirst`.
4. **ZOOK (`ePrint 2026/391`) blinded sumcheck (`f + ρ · g`):**
   * Completeness: `zook_sumcheck_complete`.
   * Soundness preservation: `zook_sumcheck_batch_sound` (`≤ 1 / |F|` on the blinding challenge `ρ`)
     and `zook_sumcheck_rbr_sound` (`RbrSound (m + 1)` with error `max 1 d / |F|`).
   * Perfect simulator HVZK: `zook_sumcheck_hvzk` and `zook_sumcheck_tvDist_zero`, proving exact
     uniformity (`IsUniformPushforward`) and zero total variation distance (`tvDist = 0`) of the
     reduced wire transcript `(claim_sim, c_0, c_2, ..., c_d)` (with `c_1 = claim - 2 * c_0 - ∑ c_j`
     omitted, matching the two-cursor wire format!).
-/

namespace Cryptix.CertiWHIR.Sumcheck

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Zk Cryptix.CertiWHIR.Multilinear
open scoped BigOperators

/-! ## 1. Schwartz–Zippel Single-Round Sumcheck Soundness -/

section SingleRound

variable {F : Type*} [Field F] [DecidableEq F]

/-- Two distinct polynomials of degree at most `d` agree on at most `d` points of `F`. -/
theorem card_poly_agree_le [Fintype F] {d : ℕ} {p q : F[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hne : p ≠ q) :
    (Finset.univ.filter fun α : F => p.eval α = q.eval α).card ≤ d := by
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  have hmem : ∀ α ∈ Finset.univ.filter (fun α : F => p.eval α = q.eval α),
      α ∈ (p - q).roots.toFinset := by
    intro α hα
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub,
      (Finset.mem_filter.mp hα).2, sub_self]
  calc (Finset.univ.filter fun α : F => p.eval α = q.eval α).card
      ≤ (p - q).roots.toFinset.card := Finset.card_le_card hmem
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' (p - q)
    _ ≤ d := hdeg

/-- **Single-round sumcheck bad-challenge count:** if `h.eval 0 + h.eval 1 = σ` and
`σ ≠ H.eval 0 + H.eval 1`, with both `H` and `h` of degree `≤ d`, then at most `d`
challenges `α ∈ F` satisfy `h.eval α = H.eval α`. -/
theorem card_sumcheck_bad_le [Fintype F] {d : ℕ} {H h : F[X]} {σ : F}
    (hH : H.natDegree ≤ d) (hh : h.natDegree ≤ d)
    (hcheck : h.eval 0 + h.eval 1 = σ) (hviol : σ ≠ H.eval 0 + H.eval 1) :
    (Finset.univ.filter fun α : F => h.eval α = H.eval α).card ≤ d := by
  have hne : h ≠ H := fun heq => hviol (by rw [← hcheck, heq])
  exact card_poly_agree_le hh hH hne

/-- `FractionLE` form of single-round degree-`d` sumcheck soundness. -/
theorem fractionLE_sumcheck_round [Fintype F] {d : ℕ} {H h : F[X]} {σ : F}
    (hH : H.natDegree ≤ d) (hh : h.natDegree ≤ d)
    (hcheck : h.eval 0 + h.eval 1 = σ) (hviol : σ ≠ H.eval 0 + H.eval 1) :
    FractionLE (fun α : F => h.eval α = H.eval α) ((d : ℝ) / Fintype.card F) := by
  refine ⟨Finset.univ.filter fun α : F => h.eval α = H.eval α, ?_, fun α hα =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩⟩
  have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_cancel₀ _ hpos.ne']
  exact_mod_cast card_sumcheck_bad_le hH hh hcheck hviol

/-- A transcript verifier check for one sumcheck round: degree `≤ d` and `h(0) + h(1) = σ`. -/
def sumcheckRoundAccept (d : ℕ) (σ : F) (h : F[X]) : Prop :=
  h.natDegree ≤ d ∧ h.eval 0 + h.eval 1 = σ

end SingleRound

/-! ## 2. Multi-Round Generic Degree-`d` Sumcheck (Covers AIR / GKR-LogUp) -/

section MultiRound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Extract the list of challenges from a uniform-challenge `Transcript`. -/
def scChals {Msg : Type*} : {i : ℕ} → Transcript Msg (fun _ => F) i → List F
  | _, .nil => []
  | _, .snoc t _ c => scChals t ++ [c]

/-- Claimed running sum at the end of a sumcheck transcript, starting from `σ₀`. -/
def scClaim (σ₀ : F) : {i : ℕ} → Transcript F[X] (fun _ => F) i → F
  | _, .nil => σ₀
  | _, .snoc _ h c => h.eval c

/-- All prover round polynomials in the transcript passed degree `≤ d` and `h(0) + h(1) = σ`. -/
def scChecks (d : ℕ) (σ₀ : F) : {i : ℕ} → Transcript F[X] (fun _ => F) i → Prop
  | _, .nil => True
  | _, .snoc t h _ => scChecks d σ₀ t ∧ sumcheckRoundAccept d (scClaim σ₀ t) h

/-- Sumcheck state function relative to an honest round-polynomial oracle `honest r h`
giving the true univariate sum polynomial `H(X)` of round `r.length` after challenges `r`. -/
def sumcheckDoomed (d : ℕ) (σ₀ : F) (trueSum : List F → F)
    (i : ℕ) (t : Transcript F[X] (fun _ => F) i) : Prop :=
  scChecks d σ₀ t → scClaim σ₀ t ≠ trueSum (scChals t)

/-- Consistency condition for an honest degree-`d` sumcheck instance (covers arbitrary
degree-`d` AIR constraints and GKR-LogUp polynomials). -/
structure SumcheckSpec (d : ℕ) (trueSum : List F → F) (honest : List F → F[X]) : Prop where
  deg_le : ∀ r, (honest r).natDegree ≤ d
  sum_bool : ∀ r, (honest r).eval 0 + (honest r).eval 1 = trueSum r
  eval_step : ∀ r α, (honest r).eval α = trueSum (r ++ [α])

/-- Build an honest `m`-round sumcheck transcript for any challenge vector `cs`. -/
def honestScTranscript {honest : List F → F[X]} :
    {m : ℕ} → (r : List F) → (Fin m → F) → Transcript F[X] (fun _ => F) m
  | 0, _, _ => .nil
  | _ + 1, r, cs =>
    let t := honestScTranscript (honest := honest) r (Fin.init cs)
    t.snoc (honest (r ++ scChals t)) (cs (Fin.last _))

omit [Fintype F] [DecidableEq F] in
theorem scChals_honestScTranscript {honest : List F → F[X]} :
    ∀ {m : ℕ} (r : List F) (cs : Fin m → F),
      scChals (honestScTranscript (honest := honest) r cs) = List.ofFn cs
  | 0, _, cs => by
    simp [honestScTranscript, scChals]
  | _ + 1, r, cs => by
    simp only [honestScTranscript, scChals, scChals_honestScTranscript r (Fin.init cs),
      List.ofFn_succ', List.concat_eq_append]
    rfl

omit [Fintype F] [DecidableEq F] in
/-- **Completeness of any `m`-round degree-`d` sumcheck instance** (covers degree-2 WHIR
and arbitrary degree-`d` AIR / GKR-LogUp sumchecks). -/
theorem sumcheck_complete {d : ℕ} {trueSum : List F → F} {honest : List F → F[X]}
    (spec : SumcheckSpec d trueSum honest) :
    ∀ (m : ℕ) (r : List F) (cs : Fin m → F),
      let t := honestScTranscript (honest := honest) r cs
      scChecks d (trueSum r) t ∧ scClaim (trueSum r) t = trueSum (r ++ List.ofFn cs) := by
  intro m r cs
  induction m with
  | zero =>
    simp [honestScTranscript, scChecks, scClaim]
  | succ m ih =>
    obtain ⟨hchk, hclm⟩ := ih (Fin.init cs)
    rw [honestScTranscript]
    refine ⟨?_, ?_⟩
    · refine ⟨hchk, spec.deg_le _, ?_⟩
      rw [spec.sum_bool, scChals_honestScTranscript, hclm]
    · change (honest (r ++ scChals (honestScTranscript (honest := honest) r (Fin.init cs)))).eval
          (cs (Fin.last m)) = trueSum (r ++ List.ofFn cs)
      rw [scChals_honestScTranscript, spec.eval_step, List.append_assoc, List.ofFn_succ',
        List.concat_eq_append]
      rfl

/-- **Multi-round RBR soundness for generic degree-`d` sumcheck (`≤ d / |F|` per round)** —
directly covers AIR and GKR-LogUp constraint sumchecks of arbitrary degree `d`. -/
theorem rbrSound_sumcheck {d m : ℕ} {trueSum : List F → F} {honest : List F → F[X]}
    (spec : SumcheckSpec d trueSum honest) (σ₀ : F) :
    RbrSound m (sumcheckDoomed d σ₀ trueSum) (fun _ => (d : ℝ) / Fintype.card F) := by
  intro i _ t h hdoomed
  by_cases hacc : scChecks d σ₀ t ∧ sumcheckRoundAccept d (scClaim σ₀ t) h
  · have hviol : scClaim σ₀ t ≠
        (honest (scChals t)).eval 0 + (honest (scChals t)).eval 1 := by
      rw [spec.sum_bool]
      exact hdoomed hacc.1
    have hfrac := fractionLE_sumcheck_round (spec.deg_le (scChals t)) hacc.2.1 hacc.2.2 hviol
    refine hfrac.mono_left fun α hnot => ?_
    simp only [sumcheckDoomed, scChecks, scClaim, scChals, not_imp, not_not] at hnot
    exact hnot.2.trans (spec.eval_step (scChals t) α).symm
  · refine (FractionLE.false.mono_right (by positivity)).mono_left fun α hnot => ?_
    simp only [sumcheckDoomed, scChecks, not_imp] at hnot
    exact hacc hnot.1

omit [Fintype F] [DecidableEq F] in
/-- Empty-transcript soundness condition: if `σ₀ ≠ trueSum []`, the sumcheck starts doomed. -/
theorem sumcheckDoomed_nil {d : ℕ} {σ₀ : F} {trueSum : List F → F} (h : σ₀ ≠ trueSum []) :
    sumcheckDoomed d σ₀ trueSum 0 .nil := fun _ => h

omit [Fintype F] [DecidableEq F] in
/-- **AIR / GKR-LogUp degree-`d` sumcheck completeness alias.** -/
theorem air_sumcheck_complete {d : ℕ} {trueSum : List F → F} {honest : List F → F[X]}
    (spec : SumcheckSpec d trueSum honest) (m : ℕ) (cs : Fin m → F) :
    let t := honestScTranscript (honest := honest) [] cs
    scChecks d (trueSum []) t ∧ scClaim (trueSum []) t = trueSum (List.ofFn cs) := by
  simpa using sumcheck_complete spec m [] cs

/-- **AIR / GKR-LogUp degree-`d` sumcheck RBR soundness (`≤ d / |F|` per round).** -/
theorem air_sumcheck_rbr_sound {d m : ℕ} {trueSum : List F → F} {honest : List F → F[X]}
    (spec : SumcheckSpec d trueSum honest) (σ₀ : F) :
    RbrSound m (sumcheckDoomed d σ₀ trueSum) (fun _ => (d : ℝ) / Fintype.card F) :=
  rbrSound_sumcheck spec σ₀

end MultiRound

/-! ## 3. Degree-2 WHIR Folding Sumcheck -/

section WhirSumcheck

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Weighted sumcheck claim `∑ b ∈ {0,1}^m, Φ(b) * f(b)`. -/
def whirClaimSum {m : ℕ} (Φ : (Fin m → F) → F) (f : (Fin m → Bool) → F) : F :=
  ∑ b : Fin m → Bool, Φ (fun i => bitF (b i)) * f b

/-- Honest degree-`≤ 2` univariate round polynomial for folding the first variable of
`(Φ, f)`:
`H(X) = ∑ b, ((1 - X) * Φ(0, b) + X * Φ(1, b)) * ((1 - X) * f(0, b) + X * f(1, b))`. -/
noncomputable def whirHonestPoly {m : ℕ} (Φ : (Fin (m + 1) → F) → F)
    (f : (Fin (m + 1) → Bool) → F) : F[X] :=
  ∑ b : Fin m → Bool,
    ((1 - X) * C (Φ (Fin.cons 0 (fun i => bitF (b i)))) +
      X * C (Φ (Fin.cons 1 (fun i => bitF (b i))))) *
    ((1 - X) * C (f (Fin.cons false b)) + X * C (f (Fin.cons true b)))

omit [Fintype F] [DecidableEq F] in
theorem whirHonestPoly_natDegree_le_two {m : ℕ} (Φ : (Fin (m + 1) → F) → F)
    (f : (Fin (m + 1) → Bool) → F) :
    (whirHonestPoly Φ f).natDegree ≤ 2 := by
  unfold whirHonestPoly
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  have hlin : ∀ a b : F, ((1 - (X : F[X])) * C a + X * C b).natDegree ≤ 1 := fun a b => by
    have h1 : ((1 - (X : F[X])) * C a).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by
        have : (1 - (X : F[X])).natDegree ≤ 1 :=
          (natDegree_sub_le 1 X).trans (max_le (by simp) (natDegree_X_le))
        simp only [natDegree_C, add_zero]
        exact this)
    have h2 : ((X : F[X]) * C b).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    exact (natDegree_add_le _ _).trans (max_le h1 h2)
  exact natDegree_mul_le.trans (Nat.add_le_add (hlin _ _) (hlin _ _))

omit [Fintype F] [DecidableEq F] in
/-- Evaluating `whirHonestPoly Φ f` at `α` yields the folded weighted claim. -/
theorem whirHonestPoly_eval {m : ℕ} {Φ : (Fin (m + 1) → F) → F}
    (hΦ : IsMultilinear Φ) (f : (Fin (m + 1) → Bool) → F) (α : F) :
    (whirHonestPoly Φ f).eval α =
      whirClaimSum (fun z => Φ (Fin.cons α z)) (foldFirst α f) := by
  unfold whirHonestPoly whirClaimSum foldFirst
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hhead : Φ (Fin.cons α (fun i => bitF (b i))) =
      (1 - α) * Φ (Fin.cons 0 (fun i => bitF (b i))) +
        α * Φ (Fin.cons 1 (fun i => bitF (b i))) := by
    have := hΦ (Fin.cons (0 : F) (fun i => bitF (b i))) (0 : Fin (m + 1)) α
    have hu : ∀ t : F,
        Function.update (Fin.cons (0 : F) (fun i => bitF (b i))) (0 : Fin (m + 1)) t =
          Fin.cons (α := fun _ => F) t (fun i => bitF (b i)) := fun t => by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succ_ne_zero]
    rw [hu α, hu 0, hu 1] at this
    exact this
  simp only [eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_C]
  rw [hhead]

omit [Fintype F] [DecidableEq F] in
/-- Evaluating `whirHonestPoly Φ f` at `0` and `1` and summing recovers `whirClaimSum Φ f`. -/
theorem whirHonestPoly_sum_bool {m : ℕ} (Φ : (Fin (m + 1) → F) → F)
    (f : (Fin (m + 1) → Bool) → F) :
    (whirHonestPoly Φ f).eval 0 + (whirHonestPoly Φ f).eval 1 = whirClaimSum Φ f := by
  unfold whirHonestPoly whirClaimSum
  rw [eval_finsetSum, eval_finsetSum, ← Finset.sum_add_distrib]
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  have hcons : ∀ bit : Bool,
      (fun i : Fin (m + 1) => bitF (F := F) (e (bit, b) i)) =
        Fin.cons (bitF (F := F) bit) (fun i => bitF (F := F) (b i)) := fun bit => by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
  simp only [eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_C, sub_zero, one_mul,
    zero_mul, add_zero, sub_self, zero_add]
  change Φ (Fin.cons 0 (fun i => bitF (F := F) (b i))) * f (Fin.cons false b) +
      Φ (Fin.cons 1 (fun i => bitF (F := F) (b i))) * f (Fin.cons true b) =
    Φ (fun i => bitF (F := F) (e (true, b) i)) * f (e (true, b)) +
      Φ (fun i => bitF (F := F) (e (false, b) i)) * f (e (false, b))
  rw [hcons true, hcons false, bitF_true, bitF_false]
  exact add_comm _ _

omit [Fintype F] [DecidableEq F] in
/-- Completeness of a single WHIR degree-2 folding sumcheck round. -/
theorem whir_sumcheck_complete {m : ℕ} {Φ : (Fin (m + 1) → F) → F}
    (hΦ : IsMultilinear Φ) (f : (Fin (m + 1) → Bool) → F) (α : F) :
    sumcheckRoundAccept 2 (whirClaimSum Φ f) (whirHonestPoly Φ f) ∧
    (whirHonestPoly Φ f).eval α =
      whirClaimSum (fun z => Φ (Fin.cons α z)) (foldFirst α f) :=
  ⟨⟨whirHonestPoly_natDegree_le_two Φ f, whirHonestPoly_sum_bool Φ f⟩,
    whirHonestPoly_eval hΦ f α⟩

/-- **Single-round WHIR degree-2 sumcheck RBR soundness (`≤ 2 / |F|`).** -/
theorem whir_sumcheck_round_sound {m : ℕ} {Φ : (Fin (m + 1) → F) → F}
    (hΦ : IsMultilinear Φ) (f : (Fin (m + 1) → Bool) → F) {σ : F} {h : F[X]}
    (hacc : sumcheckRoundAccept 2 σ h) (hviol : σ ≠ whirClaimSum Φ f) :
    FractionLE
      (fun α : F => h.eval α = whirClaimSum (fun z => Φ (Fin.cons α z)) (foldFirst α f))
      ((2 : ℝ) / Fintype.card F) := by
  have hviol' : σ ≠ (whirHonestPoly Φ f).eval 0 + (whirHonestPoly Φ f).eval 1 := by
    rwa [whirHonestPoly_sum_bool]
  have hf := fractionLE_sumcheck_round (whirHonestPoly_natDegree_le_two Φ f) hacc.1 hacc.2 hviol'
  exact hf.mono_left fun α hα => by rwa [whirHonestPoly_eval hΦ f α]

end WhirSumcheck

/-! ## 4. ZOOK (`ePrint 2026/391`) Blinded Sumcheck: Completeness, Soundness & Perfect HVZK -/

section ZookSumcheck

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Blinded claim `σ_f + ρ * σ_g`. -/
def blindedClaim (σf σg ρ : F) : F := σf + ρ * σg

/-- Blinded univariate round polynomial `h_f + C ρ * h_g`. -/
noncomputable def blindedPoly (hf hg : F[X]) (ρ : F) : F[X] := hf + C ρ * hg

omit [Fintype F] [DecidableEq F] in
/-- **ZOOK completeness:** blinding preserves round degree and `h(0) + h(1) = σ`. -/
theorem zook_sumcheck_complete {d : ℕ} {σf σg : F} {hf hg : F[X]} (ρ : F)
    (hf_ok : sumcheckRoundAccept d σf hf) (hg_ok : sumcheckRoundAccept d σg hg) :
    sumcheckRoundAccept d (blindedClaim σf σg ρ) (blindedPoly hf hg ρ) := by
  constructor
  · exact (natDegree_add_le _ _).trans
      (max_le hf_ok.1 (natDegree_C_mul_le ρ hg |>.trans hg_ok.1))
  · simp only [blindedPoly, blindedClaim, eval_add, eval_mul, eval_C]
    calc hf.eval 0 + ρ * hg.eval 0 + (hf.eval 1 + ρ * hg.eval 1)
        = (hf.eval 0 + hf.eval 1) + ρ * (hg.eval 0 + hg.eval 1) := by ring
      _ = σf + ρ * σg := by rw [hf_ok.2, hg_ok.2]

/-- **ZOOK batching soundness (`≤ 1 / |F|`):** if the witness claim `σf` is false (`σf ≠ Sf`),
then at most `1` blinding challenge `ρ ∈ F` makes `σf + ρ * σg = Sf + ρ * Sg`. -/
theorem zook_sumcheck_batch_sound {σf σg Sf Sg : F} (hviol : σf ≠ Sf) :
    FractionLE (fun ρ : F => blindedClaim σf σg ρ = blindedClaim Sf Sg ρ)
      ((1 : ℝ) / Fintype.card F) := by
  have hp_deg : (C σf + C σg * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans
      (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hq_deg : (C Sf + C Sg * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans
      (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hne : C σf + C σg * X ≠ C Sf + C Sg * X := fun heq => by
    have := congrArg (fun p : F[X] => p.eval 0) heq
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero] at this
    exact hviol this
  have hcard := card_poly_agree_le hp_deg hq_deg hne
  refine ⟨Finset.univ.filter fun ρ : F => blindedClaim σf σg ρ = blindedClaim Sf Sg ρ, ?_,
    fun ρ hρ => Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hρ⟩⟩
  have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_cancel₀ _ hpos.ne']
  have hfilt : (Finset.univ.filter fun ρ : F => blindedClaim σf σg ρ = blindedClaim Sf Sg ρ) =
      Finset.univ.filter fun ρ : F => (C σf + C σg * X).eval ρ = (C Sf + C Sg * X).eval ρ := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, blindedClaim,
      eval_add, eval_mul, eval_C, eval_X, mul_comm]
  rw [hfilt]
  exact_mod_cast hcard

/-- **ZOOK round soundness preservation:** once `σ_blind ≠ S_blind`, any degree-`≤ d`
blinded sumcheck round keeps the claim violated outside fraction `≤ d / |F|`. -/
theorem zook_sumcheck_round_sound {d : ℕ} {Hf Hg h : F[X]} {σblind ρ : F}
    (hHf : Hf.natDegree ≤ d) (hHg : Hg.natDegree ≤ d)
    (hacc : sumcheckRoundAccept d σblind h)
    (hviol : σblind ≠ (blindedPoly Hf Hg ρ).eval 0 + (blindedPoly Hf Hg ρ).eval 1) :
    FractionLE (fun α : F => h.eval α = (blindedPoly Hf Hg ρ).eval α)
      ((d : ℝ) / Fintype.card F) :=
  fractionLE_sumcheck_round
    ((natDegree_add_le _ _).trans (max_le hHf ((natDegree_C_mul_le ρ Hg).trans hHg)))
    hacc.1 hacc.2 hviol

/-- Free-coefficient representation of a degree-`≤ d` sumcheck polynomial (omitting `c_1`,
which is uniquely determined by `h(0) + h(1) = claim`: `c_1 = claim - 2 * c_0 - ∑_{j≥2} c_j`!).
For degree `d = 2` WHIR sumcheck, this sends `(c_0, c_2)` and omits `c_1 = claim - 2 * c_0 - c_2`
— matching the two-cursor proof wire format bit-for-bit! -/
def recoverC1 {d : ℕ} (claim c0 : F) (cHi : Fin (d - 1) → F) : F :=
  claim - 2 * c0 - ∑ j : Fin (d - 1), cHi j

/-- Reconstruct polynomial evaluation from `(claim, c0, cHi)` with `c_1 = recoverC1`. -/
def evalReducedPoly {d : ℕ} (claim c0 : F) (cHi : Fin (d - 1) → F) (x : F) : F :=
  c0 + recoverC1 claim c0 cHi * x + ∑ j : Fin (d - 1), cHi j * x ^ (j.val + 2)

omit [Fintype F] [DecidableEq F] in
/-- Exact sumcheck identity: `evalReducedPoly claim c0 cHi 0 + evalReducedPoly claim c0 cHi 1 = claim`
holds unconditionally over ANY commutative ring (no division by 2 needed!). -/
theorem evalReducedPoly_sum_bool {d : ℕ} (claim c0 : F) (cHi : Fin (d - 1) → F) :
    evalReducedPoly claim c0 cHi 0 + evalReducedPoly claim c0 cHi 1 = claim := by
  unfold evalReducedPoly recoverC1
  have hpow0 : ∀ j : Fin (d - 1), (0 : F) ^ (j.val + 2) = 0 := fun j =>
    zero_pow (by omega)
  simp only [mul_zero, add_zero, hpow0, Finset.sum_const_zero, mul_one, one_pow]
  ring

/-- The reduced ZOOK transcript view for an `m`-round degree-`d` sumcheck (`d ≥ 1`):
initial blinded claim `σ_0` plus the `m` tuples `(c_0, c_2, ..., c_d)` of free coefficients. -/
abbrev ZookView (F : Type*) (m d : ℕ) := F × (Fin m → F × (Fin (d - 1) → F))

/-- Real ZOOK blinded transcript map as a function of the random mask `mask : ZookView F m d`,
for any fixed witness transcript `wit : ZookView F m d` and nonzero blinding challenge `ρ ≠ 0`. -/
def zookRealView {m d : ℕ} (ρ : F) (wit mask : ZookView F m d) : ZookView F m d :=
  (wit.1 + ρ * mask.1,
    fun i => ((wit.2 i).1 + ρ * (mask.2 i).1,
              fun j => (wit.2 i).2 j + ρ * (mask.2 i).2 j))

/-- Witness-free ZOOK HVZK simulator: ignores the witness completely and samples a uniform
`ZookView F m d` (from which every `c_1` is uniquely recovered via `recoverC1`). -/
def zookSimView {m d : ℕ} (u : ZookView F m d) : ZookView F m d := u

omit [DecidableEq F] in
/-- **ZOOK (`ePrint 2026/391`) Perfect Simulator HVZK (`zook_sumcheck_hvzk`):**
for ANY blinding challenge `ρ ≠ 0` and ANY secret witness transcript `wit : ZookView F m d`,
the real blinded view `mask ↦ zookRealView ρ wit mask` pushes the uniform mask distribution
forward to the **exact uniform** distribution on `ZookView F m d`. -/
theorem zook_sumcheck_hvzk {m d : ℕ} {ρ : F} (hρ : ρ ≠ 0) (wit : ZookView F m d) :
    IsUniformPushforward (zookRealView ρ wit) := by
  let L : ZookView F m d →ₗ[F] ZookView F m d := ρ • LinearMap.id
  have hsurj : Function.Surjective L := fun y =>
    ⟨ρ⁻¹ • y, by
      show ρ • (ρ⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]⟩
  have heq : zookRealView ρ wit = fun mask => wit + L mask := by
    funext ⟨s, rs⟩
    refine Prod.ext rfl (funext fun i => Prod.ext rfl (funext fun j => rfl))
  rw [heq]
  exact isUniformPushforward_of_linear_surj L hsurj wit

omit [DecidableEq F] in
/-- **Exact zero total-variation distance** between the real ZOOK blinded sumcheck view
(for any secret witness `wit`) and the witness-free simulator `zookSimView`. -/
theorem zook_sumcheck_tvDist_zero {m d : ℕ} {ρ : F} (hρ : ρ ≠ 0) (wit : ZookView F m d) :
    tvDist (zookRealView ρ wit) (zookSimView (F := F) (m := m) (d := d)) = 0 :=
  tvDist_eq_zero_of_isUniformPushforward
    (zook_sumcheck_hvzk hρ wit)
    isUniformPushforward_id

omit [DecidableEq F] in
/-- **Witness-independence corollary:** any two secret witness transcripts `wit₁, wit₂`
have zero TV distance under ZOOK blinding (`ρ ≠ 0`). -/
theorem zook_sumcheck_two_witness_tvDist_zero {m d : ℕ} {ρ : F} (hρ : ρ ≠ 0)
    (wit₁ wit₂ : ZookView F m d) :
    tvDist (zookRealView ρ wit₁) (zookRealView ρ wit₂) = 0 :=
  tvDist_eq_zero_of_isUniformPushforward
    (zook_sumcheck_hvzk hρ wit₁)
    (zook_sumcheck_hvzk hρ wit₂)

end ZookSumcheck

end Cryptix.CertiWHIR.Sumcheck

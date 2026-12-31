import CryptixProofs.CertiAkita.WeightedInter

/-!
# Concrete conditional rates at M22 rounds 1 through 4

Each line-MCA test is charged together with the sum-check discrepancy
and failed challenge scan for the same stored answer. The numerical
bound uses the four actual round certificates.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Inter

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical

set_option exponentiation.threshold 384

variable {k m : ℕ}

theorem max_count (lo : 1 ≤ k) (hi : k < 5) :
    maxList k ≤ 239 ∧ (stage k).subLineMcaNum 1 ≤ 1659093199051683472 ∧
    (stage k).subLineMcaNum 2 ≤ 1659093199051683472 ∧
    (stage k).subLineMcaNum 3 ≤ 1659093199051683472 := by
  interval_cases k <;> decide +kernel

attribute [local irreducible] stage maxList leaves logSize candidates word

private theorem line_rate {i : ℕ} (hi : (stage k).subFoldOK259 i)
    {E : Finset Fp5Model} (size : E.card = (stage k).cert.n / 2^i)
    (rep f : Word) :
    FractionLE (line k i E rep f) (((stage k).subLineMcaNum i : ℝ) / Fintype.card Fp5Model) := by
  let r := stage k
  have hJ : E.card * (r.cert.d/2^i - 1) < ((r.cert.thrLo + 2^i - 1)/2^i)^2 := by
    rw [size];exact hi.1
  obtain ⟨bad,bound,back⟩ :=
    whir_line_fold_mca_fp5 E _ _ hJ (evenWord f rep) (oddWord f rep)
  refine ⟨bad,?_,?_⟩
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    apply Nat.cast_le.mpr
    rw [size] at bound
    dsimp only [r] at bound
    exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rintro α ⟨P,d,B,sub,large,agree,no⟩
    by_contra clean
    exact no (back α clean P d B sub large agree)

def answer (test : Fp5Model → Prop) (y : WhirQromY) :=
  xofHit1 (wordsOf y) test

private theorem joint {i : ℕ} (hi : (stage k).subFoldOK259 i)
    (hnum : (stage k).subLineMcaNum i ≤ 1659093199051683472)
    {E : Finset Fp5Model} (size : E.card = (stage k).cert.n / 2^i)
    (rep f : Word) (L : Finset Fp5Model[X]) (hL : L.card ≤ 239)
    (T : Fp5Model[X] → (Fin (m+1) → Bool) → Fp5Model)
    (w : (Fin (m+1) → Bool) → Fp5Model) (v a b : Fp5Model) :
    FractionLE (answer (fun x => line k i E rep f x ∨ scStepBad L T w v a b x))
      ((3/4:ℝ)/2^259) := by
  have test := (line_rate hi size rep f).or (fractionLE_scStepBad L hL T w v a b)
  refine ((fractionLE_whirQromY_abs_ext5 test).mono_left ?_).mono_right ?_
  · rintro y (no | ⟨j,x,scan,bad⟩)
    · change xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = none at no
      rw [no];trivial
    · change xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (j,x) at scan
      rw [scan];exact bad
  · rw [← add_div,Fp5Model.card_fp5Model]
    have n : ((stage k).subLineMcaNum i : ℝ) ≤ 1659093199051683472 := by exact_mod_cast hnum
    calc
      _ ≤ ((1659093199051683472:ℝ)+↑(2*239:ℕ))/↑(Goldilocks.order^5) + 5/2^384 := by gcongr
      _ ≤ _ := by norm_num [Goldilocks.order]

theorem rate₁ (lo : 1 ≤ k) (hi : k < 5) (D : Table) (e : RoundEntryState (m+3)) (a b : EF) :
    FractionLE (answer (test₁ k D e a b)) ((3/4:ℝ)/2^259) := by
  have c := max_count lo hi
  obtain ⟨domEq,limit,n⟩ := shape hi
  have size : (cosetDom1 (logSize k) (leaves k)).card = (stage k).cert.n / 2^1 := by
    rw [cosetDom1_card domEq limit,n,pow_one]
  exact joint (stage_ok hi).2.1 c.2.1 size (cosetRep1 _ _) _
    _ ((list_size hi _ _).trans c.1) (polyTable (m+3)) e.wt e.claim a.toModel b.toModel

theorem rate₂ (lo : 1 ≤ k) (hi : k < 5) (D : Table) (s₁ : InterSc1State m) (a b : EF) :
    FractionLE (answer (test₂ k D s₁ a b)) ((3/4:ℝ)/2^259) := by
  have c := max_count lo hi
  obtain ⟨domEq,limit,n⟩ := shape hi
  have size : (cosetDom2 (logSize k) (leaves k)).card = (stage k).cert.n / 2^2 := by
    rw [cosetDom2_card domEq limit,n]
    rfl
  exact joint (stage_ok hi).2.2.1 c.2.2.1 size (cosetRep2 _ _) _
    _ ((list_size hi _ _).trans c.1)
    (fun P => foldFirst s₁.α0.toModel (polyTable (m+3) P)) s₁.wt1 s₁.claim1 a.toModel b.toModel

theorem rate₃ (lo : 1 ≤ k) (hi : k < 5) (D : Table) (s₂ : InterSc2State m) (a b : EF) :
    FractionLE (answer (test₃ k D s₂ a b)) ((3/4:ℝ)/2^259) := by
  have c := max_count lo hi
  obtain ⟨domEq,limit,n⟩ := shape hi
  have size : (cosetDom3 (logSize k) (leaves k)).card = (stage k).cert.n / 2^3 := by
    rw [cosetDom3_card domEq limit,n]
    rfl
  exact joint (stage_ok hi).2.2.2.1 c.2.2.2 size (cosetRep3 _ _) _
    _ ((list_size hi _ _).trans c.1)
    (fun P => foldFirst s₂.α1.toModel (foldFirst s₂.s1.α0.toModel (polyTable (m+3) P)))
    s₂.wt2 s₂.claim2 a.toModel b.toModel

end Cryptix.CertiAkita.BlindedHop.Weighted.Inter

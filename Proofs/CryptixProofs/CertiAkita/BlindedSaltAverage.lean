import CryptixProofs.CertiFRI.Qrom.StdEquiv
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofBase

/-!
# Average query amplitude at hidden locations

The changed inputs are indexed by a uniform hidden variable. When each
fixed input is changed with probability at most δ, the average amplitude
of a fixed normalized query on the changed inputs is at most √δ.
For a family of independent salts, a possible change at a key requires
guessing one coordinate of that family.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Zk
open scoped Classical

variable {Ω A X W : Type*} [Fintype Ω] [Fintype A] [Fintype X] [Fintype W]

def indicator (p : Prop) : ℝ := if p then 1 else 0

/-- A bound for every fixed query key, over the hidden variable alone. -/
def Rare (bad : Ω → X → Prop) (δ : ℝ) := ∀ x, avg (fun ω => indicator (bad ω x)) ≤ δ

theorem avg_sum (f : A → Ω → ℝ) :
    avg (fun ω => ∑ a, f a ω) = ∑ a, avg (f a) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem avg_mul (f : Ω → ℝ) (c : ℝ) : avg (fun ω => f ω * c) = avg f * c := by
  rw [avg, avg, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem avg_normQ [Nonempty Ω] (f : Ω → QState A) :
    avg (fun ω => normQ (f ω)) ≤ Real.sqrt (avg (fun ω => sqNorm (f ω))) := by
  have count : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => normQ (f ω)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, normQ_sq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at cs
  apply Real.le_sqrt_of_sq_le
  rw [avg, avg, div_pow, sq (Fintype.card Ω : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ count).mpr cs) count.le

/-- A projection onto all work-register values above the changed inputs. -/
def restricted (bad : Ω → X → Prop) (ψ : QState (X × W)) (ω : Ω) :=
  proj (fun p : X × W => bad ω p.1) ψ

theorem avg_weight {bad : Ω → X → Prop} {δ : ℝ} (rate : Rare bad δ)
    {ψ : QState (X × W)} (unit : IsUnitState ψ) :
    avg (fun ω => sqNorm (restricted bad ψ ω)) ≤ δ := by
  let f := fun p : X × W => fun ω => indicator (bad ω p.1) * ‖ψ p‖ ^ 2
  have weight (ω : Ω) : sqNorm (restricted bad ψ ω) = ∑ p, f p ω := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : bad ω p.1 <;> simp [f, restricted, proj, indicator, h]
  simp_rw [weight]
  rw [avg_sum f]
  calc
    _ ≤ ∑ p, δ * ‖ψ p‖ ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      dsimp only [f]
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_right (rate p.1) (sq_nonneg _)
    _ = δ := by
      rw [← Finset.mul_sum]
      exact (congrArg (δ * ·) unit).trans (mul_one δ)

theorem avg_amplitude [Nonempty Ω] {bad : Ω → X → Prop} {δ : ℝ} (rate : Rare bad δ)
    {ψ : QState (X × W)} (unit : IsUnitState ψ) :
    avg (fun ω => normQ (restricted bad ψ ω)) ≤ Real.sqrt δ :=
  (avg_normQ _).trans (Real.sqrt_le_sqrt (avg_weight rate unit))

section Salts

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]

/-- A key can guess at most one salt per row. Absence of a guess is allowed. -/
def guessed (decode : X → I → Option S) (σ : I → S) (x : X) :=
  ∃ i, decode x i = some (σ i)

theorem coordinate (i : I) (a : Option S) :
    avg (fun σ : I → S => indicator (a = some (σ i))) ≤ 1 / Fintype.card S := by
  rw [WholeProof.avg_pi_eval (F := fun _ : I => S) i (fun v => indicator (a = some v))]
  cases a with
  | none => simp [indicator, avg]
  | some v =>
    simp [indicator, avg]

omit [Fintype X] in
theorem guessed_rare (decode : X → I → Option S) :
    Rare (guessed decode) ((Fintype.card I : ℝ) / Fintype.card S) := by
  intro x
  let f := fun i : I => fun σ : I → S => indicator (decode x i = some (σ i))
  calc
    _ ≤ avg (fun σ => ∑ i, f i σ) := by
      apply avg_mono
      intro σ
      have pos (i : I) (_ : i ∈ Finset.univ) : 0 ≤ f i σ := by
        unfold f indicator
        split <;> norm_num
      by_cases h : guessed decode σ x
      · obtain ⟨i,e⟩ := h
        refine le_trans ?_ (Finset.single_le_sum pos (Finset.mem_univ i))
        simp [indicator, f, e, show guessed decode σ x from ⟨i,e⟩]
      · rw [indicator, ite_eq_right h]
        exact Finset.sum_nonneg pos
    _ = ∑ i, avg (f i) := avg_sum f
    _ ≤ ∑ _ : I, 1 / (Fintype.card S : ℝ) := Finset.sum_le_sum fun i _ => coordinate i (decode x i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

end Salts
end Cryptix.CertiAkita.BlindedHop.Salt

import CryptixProofs.CertiAkita.OracleRestriction
import CryptixProofs.CertiAkita.ReprogramMass
import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamirZk

/-!
# Uniform windows and simultaneous exceptions for quantum algorithms

Every injective finite list of addresses is uniform under a uniform
table. A union bound over all possible starting states also bounds
a window selected adaptively. The windows need not be independent
of one another, and the choice can depend on the measured output.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Window

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {I X Y W : Type} [Fintype I] [Fintype X] [Fintype Y] [Nonempty Y]

theorem uniform [DecidableEq X] [DecidableEq I] (e : I ↪ X) (test : (I → Y) → ℝ) :
    avg (fun H : X → Y => test (H ∘ e)) = avg test := by
  let _ : Fintype (Restriction.Extra e) :=
    inferInstanceAs (Fintype ↥((Set.range e)ᶜ : Set X))
  let part := Restriction.partition e
  let split := (Equiv.arrowCongr part.symm (Equiv.refl Y)).trans
    (Equiv.sumArrowEquivProdArrow I (Restriction.Extra e) Y)
  let score := fun p : (I → Y) × (Restriction.Extra e → Y) => test p.1
  change avg (fun H => score (split H)) = _
  rw [avg_equiv split,avg_prod]
  simp only [score,avg_const]

omit [Nonempty Y] in
theorem union (bad : I → X → Prop) {ε : ℝ}
    (each : ∀ i, avg (fun x => if bad i x then (1:ℝ) else 0) ≤ ε) :
    avg (fun x => if ∃ i, bad i x then (1:ℝ) else 0) ≤ Fintype.card I * ε := by
  let score := fun i x => if bad i x then (1:ℝ) else 0
  have nonneg : ∀ i x, 0 ≤ score i x := fun _ _ => by unfold score;split <;> norm_num
  have point : ∀ x, (if ∃ i, bad i x then (1:ℝ) else 0) ≤ ∑ i, score i x := by
    intro x
    split
    · next h =>
      obtain ⟨i,hi⟩ := h
      have le := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => score j x) (fun j _ => nonneg j x) (Finset.mem_univ i)
      simpa only [score,ite_eq_left hi] using le
    · exact Finset.sum_nonneg (fun i _ => nonneg i x)
  refine (avg_mono point).trans ?_
  rw [avg,Finset.sum_comm,Finset.sum_div]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [DecidableEq X] [Fintype W]

omit [Nonempty Y] in
theorem table_bound (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P : W → (X → Y) → Prop) (bad : (X → Y) → Prop)
    (imp : ∀ w H, P w H → bad H) :
    probability A op Q P ≤ avg (fun H => if bad H then (1:ℝ) else 0) := by
  unfold probability avg
  rw [one_div,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  split
  · exact measProb_le_one _ (Reprogram.before_unit A op H Q)
  · next no =>
    have never : ∀ w, ¬ P w H := fun w h => no (imp w H h)
    simp [measProb,sqNorm,proj,never]

end Cryptix.CertiAkita.Qrom.Window

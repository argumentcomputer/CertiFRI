import CryptixProofs.CertiAkita.BlindedSaltCoupling

/-!
# Random-oracle coupling with a salt freshness condition

The observer sees a view computed against the reference oracle and
queries the programmed oracle. This intermediate experiment is defined
on all salt vectors, including those with repeated addresses. Only the
comparison to the real game uses freshness. The amplitude estimate is
taken over the original independent salts, without conditioning them.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Observer
open scoped Classical

variable {X W Y I B : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype W] [Fintype Y] [Nonempty Y]
  (location : I → Salt64 → X)
  (view : (X → Y) → (I → Y) → B) (obs : B → Strategy X W Y)
  (aux : B → Aux X W) (q : B → ℕ)

/-- Intermediate acceptance at a fixed salt vector. The public view
uses the reference oracle even at a repeated hidden address. -/
def hybrid (σ : I → Salt64) : ℝ :=
  avg fun H : X → Y => avg fun d : I → Y =>
    let b := view H d
    accept (obs b) (aux b) (q b) (programmed location H d σ)

theorem hybrid_ideal (rows : Fintype.card I ≤ 2^24) (queries : ∀ b, q b ≤ 2^64)
    (salt : ∀ i, Function.Injective (location i)) :
    |avg (hybrid location view obs aux q) - ideal64 view obs aux q| ≤ 1 / (2:ℝ)^179 := by
  unfold hybrid ideal64
  rw [avg_comm]
  refine abs_avg_sub_le fun H => ?_
  rw [avg_comm]
  refine abs_avg_sub_le fun d => ?_
  exact gap64_of_injective _ _ _ H (programmed location H d) rows (queries (view H d))
    location salt (programmed_off location H d)

theorem real_hybrid (Good : (I → Salt64) → Prop)
    (index : ∀ σ : I → Salt64, Good σ → Function.Injective (fun i => location i (σ i)))
    (off : ∀ (σ : I → Salt64), Good σ → ∀ (G H : X → Y) (d : I → Y),
      (∀ x, (∀ i, x ≠ location i (σ i)) → G x = H x) → view G d = view H d) :
    |real64 location view obs aux q - avg (hybrid location view obs aux q)| ≤
      avg (fun σ => if Good σ then (0:ℝ) else 1) := by
  unfold real64
  refine (abs_avg_sub_le_avg _ _).trans (avg_mono fun σ => ?_)
  by_cases good : Good σ
  · rw [ite_eq_left good, exchange_average _ (index σ good) (run view obs aux q)]
    have same (H : X → Y) (d : I → Y) :
        view (Function.extend (fun i => location i (σ i)) d H) d = view H d :=
      off σ good _ _ _ (programmed_off location H d σ)
    unfold hybrid
    simp only [run, same]
    unfold programmed
    rw [sub_self, abs_zero]
  · rw [ite_eq_right good, hybrid]
    refine abs_avg_sub_le fun H => ?_
    rw [← avg_const (R := I → Y) (run view obs aux q H _)]
    refine abs_avg_sub_le fun d => ?_
    let b := view H (fun i => H (location i (σ i)))
    have real := accept_bounds (obs b) (aux b) (q b) H
    have sim := accept_bounds (obs (view H d)) (aux (view H d)) (q (view H d))
      (programmed location H d σ)
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ sim.1).trans real.2, (sub_le_self _ real.1).trans sim.2⟩

/-- Distinctness and agreement are needed only for good salt vectors.
The failure term can depend on previously fixed public salts. -/
theorem coupling64_good (Good : (I → Salt64) → Prop)
    (rows : Fintype.card I ≤ 2^24) (queries : ∀ b, q b ≤ 2^64)
    (index : ∀ σ : I → Salt64, Good σ → Function.Injective (fun i => location i (σ i)))
    (salt : ∀ i, Function.Injective (location i))
    (off : ∀ (σ : I → Salt64), Good σ → ∀ (G H : X → Y) (d : I → Y),
      (∀ x, (∀ i, x ≠ location i (σ i)) → G x = H x) → view G d = view H d) :
    |real64 location view obs aux q - ideal64 view obs aux q| ≤
      1 / (2:ℝ)^179 + avg (fun σ => if Good σ then (0:ℝ) else 1) := by
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (real_hybrid location view obs aux q Good index off)
    (hybrid_ideal location view obs aux q rows queries salt))

end Cryptix.CertiAkita.BlindedHop.Salt

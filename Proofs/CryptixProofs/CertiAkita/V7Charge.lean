import CryptixProofs.CertiAkita.V7Recorded
import CryptixProofs.CertiAkita.V7Budget

/-!
# Checked numerical bound on the recorded v7 event

The leading term costs 96/256 of the target curve. One extra share
covers the classical recording error at an answer cardinality of at
least 2^512. This section does not assume that a whole v7 transcript
round fits in one physical digest. Its query count refers to the
specified reader and its oracle program.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recording

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Stark
open scoped Classical

set_option exponentiation.threshold 512

theorem price (Q Nv : ℕ) {n : ℕ} (room : 2^512 ≤ n) :
    16 * ((Q+1+Nv:ℕ):ℝ)^2 * allowance + 2 * (Nv:ℝ) / n ≤
      97/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  have h : (2:ℝ)^512 ≤ n := by exact_mod_cast room
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
    (by positivity) h)).trans ?_
  rw [allowance]
  push_cast
  have qn : 0 ≤ (Q:ℝ) := Nat.cast_nonneg _
  have vn : 0 ≤ (Nv:ℝ) := Nat.cast_nonneg _
  nlinarith only [qn,vn,sq_nonneg (Q:ℝ),sq_nonneg (Nv:ℝ),mul_nonneg qn vn]

variable {X Y W α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype W] {fslots slots width : ℕ}
  {s : Schedule} {sys : System5} {b : BatchBounds}
  (ad : s.Admits sys.fri) (degree : sys.maxLogDegree ≤ s.maximum)
  (cert : Budget.check sys b = true)
  (d : Reader X Y fslots slots width) (fair : Fair d)
  (f : 32 ≤ fslots) (q : sys.fri.numQueries+1 ≤ slots) (w : 32 ≤ width)
  (variant : Variant5) (r : ℕ)
  (verifier : W → OracleComp (fun _ : X => Y) α) (A : Qrom.Prover X Y W)
  (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y) (blank : ∀ u, op u y₀ = u)
  (Q Nv : ℕ) (cost : ∀ z, (verifier z).QueryBound Nv)
  (space : 2^512 ≤ Fintype.card Y)

include ad degree cert fair f q w x₀ blank cost space

theorem checked :
    Qrom.probability A op Q (escape d s sys variant b.toBounds r verifier) ≤
      97/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 :=
  (recorded_bound d s sys variant b.toBounds r fair ad degree (Budget.round cert) f q w
    verifier A op x₀ y₀ blank Q Nv cost).trans (price Q Nv space)

/-- The uncovered term is measured on the same outcome as rejection
of the original relation. It must still be analyzed for the actual
physical reader, decoding and terminal argument. -/
theorem residual (failure : W → (X → Y) → Prop) :
    let event := escape d s sys variant b.toBounds r verifier
    Qrom.probability A op Q failure ≤
      Qrom.probability A op Q (fun z H => failure z H ∧ ¬ event z H) +
      97/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  intro event
  refine (Qrom.probability_split A op Q failure _ event ?_).trans
    (add_le_add le_rfl (checked ad degree cert d fair f q w variant r
      verifier A op x₀ y₀ blank Q Nv cost space))
  intro z H yes
  by_cases h : event z H
  · exact .inr h
  · exact .inl ⟨yes,h⟩

end Cryptix.CertiAkita.V7.Recording

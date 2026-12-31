import CryptixProofs.CertiAkita.BlindedSaltGood

/-!
# Averaging the salt bounds over other coins

The entire public record and independent random coins may be fixed
before sampling hidden salts. The query count may depend on that
record. For a hidden-address comparison with a common reference, each
side pays its own change in acceptance probability.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Oracle.Program Observer
open scoped Classical

variable {X W Y I J B Θ : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype W]

/-- Two separately salted oracles with the same reference oracle.
The hidden index sets and decoders may differ. -/
theorem pair64 [Fintype J] [DecidableEq J] (obs : Strategy X W Y) (ψ : Aux X W)
    (q : ℕ) (H : X → Y) (G : (I → Salt64) → X → Y) (G' : (J → Salt64) → X → Y)
    (decode : X → I → Option Salt64) (decode' : X → J → Option Salt64)
    (agree : ∀ σ x, (∀ i, decode x i ≠ some (σ i)) → G σ x = H x)
    (agree' : ∀ τ x, (∀ j, decode' x j ≠ some (τ j)) → G' τ x = H x)
    (rows : Fintype.card I ≤ 2^24) (rows' : Fintype.card J ≤ 2^24) (queries : q ≤ 2^64) :
    |avg (fun σ => accept obs ψ q (G σ)) - avg (fun τ => accept obs ψ q (G' τ))| ≤
      1 / (2:ℝ)^178 := by
  have left := gap64 obs ψ q H G decode agree rows queries
  have right := gap64 obs ψ q H G' decode' agree' rows' queries
  rw [abs_sub_comm] at right
  exact (abs_sub_le _ _ _).trans ((add_le_add left right).trans_eq (by norm_num))

variable [Fintype Θ] [Nonempty Θ]

theorem gap64_outer (obs : Θ → Strategy X W Y) (aux : Θ → Aux X W) (q : Θ → ℕ)
    (H : Θ → X → Y) (G : Θ → (I → Salt64) → X → Y)
    (decode : Θ → X → I → Option Salt64)
    (agree : ∀ θ σ x, (∀ i, decode θ x i ≠ some (σ i)) → G θ σ x = H θ x)
    (rows : Fintype.card I ≤ 2^24) (queries : ∀ θ, q θ ≤ 2^64) :
    |avg (fun θ => avg (fun σ => accept (obs θ) (aux θ) (q θ) (G θ σ))) -
      avg (fun θ => accept (obs θ) (aux θ) (q θ) (H θ))| ≤ 1 / (2:ℝ)^179 :=
  abs_avg_sub_le fun θ =>
    gap64 (obs θ) (aux θ) (q θ) (H θ) (G θ) (decode θ) (agree θ) rows (queries θ)

/-- The disclosed salts may be part of the outer coins. This charges
the average failure probability over both families of salts. -/
theorem coupling64_good_outer [DecidableEq X] [Fintype Y] [Nonempty Y]
    (location : Θ → I → Salt64 → X) (view : Θ → (X → Y) → (I → Y) → B)
    (obs : Θ → B → Strategy X W Y) (aux : Θ → B → Aux X W) (q : Θ → B → ℕ)
    (Good : Θ → (I → Salt64) → Prop)
    (rows : Fintype.card I ≤ 2^24) (queries : ∀ θ b, q θ b ≤ 2^64)
    (index : ∀ θ σ, Good θ σ → Function.Injective (fun i => location θ i (σ i)))
    (salt : ∀ θ i, Function.Injective (location θ i))
    (off : ∀ θ σ, Good θ σ → ∀ (G H : X → Y) (d : I → Y),
      (∀ x, (∀ i, x ≠ location θ i (σ i)) → G x = H x) → view θ G d = view θ H d) :
    |avg (fun θ => real64 (location θ) (view θ) (obs θ) (aux θ) (q θ)) -
      avg (fun θ => ideal64 (view θ) (obs θ) (aux θ) (q θ))| ≤
      1 / (2:ℝ)^179 + avg (fun θ => avg (fun σ => if Good θ σ then (0:ℝ) else 1)) := by
  refine (abs_avg_sub_le_avg _ _).trans ?_
  refine (avg_mono (fun θ => coupling64_good (location θ) (view θ) (obs θ) (aux θ)
    (q θ) (Good θ) rows (queries θ) (index θ) (salt θ) (off θ))).trans_eq ?_
  rw [avg_add, avg_const]

end Cryptix.CertiAkita.BlindedHop.Salt

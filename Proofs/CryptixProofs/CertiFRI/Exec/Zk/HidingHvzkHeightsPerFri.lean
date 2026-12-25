import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsPer
import CryptixProofs.CertiFRI.Theory.Zk.MultiRollIn

/-!
# Per-circuit widths and slices, with the FRI view of multi-arity folding

`hiding_hvzk_heights_per` holds for any FRI view map with the roll-in simulation property
`RollSim`; `multiRoll_rollSim` proves that property for the view of multi-arity folding with
roll-ins (`multiRollView`: every layer on its queried cosets, every rolled-in reduced opening at
its query positions, and the final polynomial), the reduced opening of layer `k + 1` being the
DEEP batch of the matrices of that height rescaled to the layer's coset (`mrRescale s`). This
file composes the two.

`hiding_hvzk_heights_per_fri`: for `n` active circuits of widths `w c` and slice counts
`S c` on several trace heights, an honest witness, good challenges and the conditions of
`multiRoll_rollSim` on the folding schedule `rs` (the first arity at least `2`; the first
folding challenge not a conjugate of `ζ`; the `A₀`-th powers of the conjugates of `ζ` distinct
and outside the layer-1 positions; the query structure; the degree budget
`A₀ · (d − 1 + |P₁|) + 1 < 2 N_top − 1`), the honest view and the simulator's view have the same
distribution, the FRI part being the whole multi-arity folding view.
-/

namespace Cryptix.CertiFRI.Zk.HidingHeightsPer

open Cryptix.CertiFRI.Zk Polynomial Module
open Cryptix.CertiFRI.Zk.HidingHeights (RollSim)

variable {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [Fintype F] [Fintype K]
variable {d n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ} {C : HCircuitPer F K d n w S P R}
  {ch : HChal C WR} {t : (c : Fin n) → Fin (w c) → F[X]} {A₀ : Fin P → K}

/-- **Honest-verifier zero knowledge for circuits of several heights, with per-circuit widths
and slices, with the multi-arity FRI view.** -/
theorem hiding_hvzk_heights_per_fri (hC : HShapeOk C) (hG : HGood C ch) (hon : HHonest C t A₀)
    {rs : List (ℕ × K)} (hlen : rs.length = R) (hR : 0 < R) (hrs : ∀ p ∈ rs, 0 < p.1)
    (hA : 2 ≤ mrArity rs 0) (c : ℕ → K) (Q : ℕ → Set K) (Pq : ℕ → Finset K)
    (hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ Pq i)
    (hxQ : ∀ k, algebraMap F K (ch.xs 0 k) ∈ Q 0)
    (hβ : (conjQuot F ch.ζ).eval (mrChal rs 0) ≠ 0)
    (hinj : Set.InjOn (fun ρ => ρ ^ mrArity rs 0) {ρ | ρ ∈ (conjQuot F ch.ζ).roots})
    (hdisj : ∀ ρ ∈ (conjQuot F ch.ζ).roots, ρ ^ mrArity rs 0 ∉ Pq 1)
    (hD : finrank F K + ch.mq 0 + 1 ≤ 2 * C.N 0)
    (hEdeg : mrArity rs 0 * (finrank F K - 1 + (Pq 1).card) + 1 < 2 * C.N 0 - 1)
    (s : Fin R → K) (hPt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1), s k * y ∈ rollPts ch k)
    (hnW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg rs 0 ((k : ℕ) + 1) < 2 * C.N 0 - 1)
    (y : HView ch (((j : Fin rs.length) → Q j → K) ×
      ((i : Fin rs.length) → Pq ((i : ℕ) + 1) → K) × K[X])) :
    unifMass (realView C ch (fun G Wf => multiRollView rs c Q Pq (mrRescale s Wf) G) t A₀) y =
      unifMass (assemble ch (fun G Wf => multiRollView rs c Q Pq (mrRescale s Wf) G)) y :=
  hiding_hvzk_heights_per hC hG hon
    (multiRoll_rollSim (hG.xs_inj 0) (natDegree_minpoly_of_prime hC.prime hG.ζ_out)
      hC.two_le hlen hR hrs hA c Q Pq hQP hxQ hβ hinj hdisj hD hEdeg s (rollPts ch)
      (rollDeg C) hPt hnW) y

end Cryptix.CertiFRI.Zk.HidingHeightsPer

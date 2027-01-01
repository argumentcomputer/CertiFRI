import CryptixProofs.CertiAkita.DirectForkTailMass

/-!
# Compatible-family guarantees at the third fold

An application supplies its own compatibility predicate or a
real-valued loss on each measured family. The shared attempt
budget and repeated-draw costs are separate from that loss.
Nothing here assumes that accepted responses have compatible
continuations or that a recovered column passes a decoder.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P : W → Hash → Prop) (R : ℕ) (pos : 0 < R)

def allowance := (Extract.loss + 1/(R:ℝ)) * occupied A Q a d P

theorem allowance_le :
    allowance A Q a d P R ≤ (1/2^267 + 1/(R:ℝ)) * width a := by
  rw [allowance,← loss_eq]
  exact mul_le_mul_of_nonneg_left (upper A Q a d P)
    (add_nonneg Extract.loss_pos.le (by positivity))

theorem weighted_cover (gain cost : Payoff W a)
    (cover : ∀ H w zs, Supported a d P H w zs → 1 ≤ gain H w zs + cost H w zs) :
    neighbors A Q a d P R ≤ weighted A Q a d P R gain + weighted A Q a d P R cost := by
  rw [← weighted_add]
  have one := weighted_const A Q a d P R 1
  rw [mul_one] at one
  rw [← one]
  exact weighted_mono A Q a d P R cover

include pos

theorem weighted_recovery (gain cost : Payoff W a)
    (cover : ∀ H w zs, Supported a d P H w zs → 1 ≤ gain H w zs + cost H w zs) :
    probability A xor Q P ≤ weighted A Q a d P R gain + weighted A Q a d P R cost +
      allowance A Q a d P R :=
  (finite A Q a d P R pos).trans (add_le_add (weighted_cover A Q a d P R gain cost cover) le_rfl)

theorem compatible (test : Event W a) (loss : ℝ)
    (miss : mass A Q a d P R (fun H w zs => ¬test H w zs) ≤ loss) :
    probability A xor Q P ≤ mass A Q a d P R test + loss +
      (Extract.loss + 1/(R:ℝ)) * occupied A Q a d P := by
  refine (finite A Q a d P R pos).trans (add_le_add ?_ le_rfl)
  rw [split_mass A Q a d P R test]
  exact add_le_add le_rfl miss

theorem compatible_width (test : Event W a) (loss : ℝ)
    (miss : mass A Q a d P R (fun H w zs => ¬test H w zs) ≤ loss) :
    probability A xor Q P ≤ mass A Q a d P R test + loss + (1/2^267 + 1/(R:ℝ)) * width a :=
  (compatible A Q a d P R pos test loss miss).trans
    (add_le_add le_rfl (allowance_le A Q a d P R))

theorem compatible_cost (test : Event W a) (cost : Payoff W a)
    (cover : ∀ H w zs, Supported a d P H w zs →
      (if test H w zs then 0 else 1) ≤ cost H w zs) :
    probability A xor Q P - allowance A Q a d P R - weighted A Q a d P R cost ≤
      mass A Q a d P R test := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  refine compatible A Q a d P R pos test _ ?_
  rw [mass_weighted]
  refine weighted_mono A Q a d P R (fun H w zs ok => ?_)
  have step := cover H w zs ok
  by_cases hit : test H w zs <;> simpa only [hit,not_true_eq_false,not_false_eq_true,
    ite_true,ite_false] using step

attribute [local irreducible] allowance

theorem compatible_witness (test : Event W a) (loss : ℝ)
    (miss : mass A Q a d P R (fun H w zs => ¬test H w zs) ≤ loss) :
    loss + allowance A Q a d P R < probability A xor Q P →
    ∃ (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a),
      0 < weight A Q a d P H t w zs ∧ count t ≤ R ∧ Supported a d P H w zs ∧ test H w zs := by
  intro paid
  refine mass_witness A Q a d P R (test:=test) ?_
  have excess (x y z r : ℝ) (first : y+z < x) (second : x ≤ r+y+z) : 0 < r := by
    linarith only [first,second]
  refine excess (probability A xor Q P) loss (allowance A Q a d P R)
    (mass A Q a d P R test) ?_ ?_
  · exact paid
  · unfold allowance
    exact compatible A Q a d P R pos test loss miss

end Cryptix.CertiAkita.Direct.Fork.Tail

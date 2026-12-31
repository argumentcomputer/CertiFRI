import CryptixProofs.CertiAkita.BlindedObserverAverage

/-!
# A quantum test of a finite classical output

The circuit, query count and auxiliary state depend only on the
classical output. It can include additional independent coins to
describe a mixture of initial states. Abort and retry information
must have the same conditional law as the rest of the output.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Observer

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical

open Cryptix.CertiFRI.Zk

variable {B X W Y : Type*} [Fintype B] [Fintype X] [Fintype W] [Fintype Y]
  [Nonempty Y] (circuit : B → Strategy X W Y) (start other : B → Aux X W) (queries : B → ℕ)

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- Acceptance probability, averaging first over a fresh independent
oracle and then over the classical experiment. -/
def observe (f : Ω → B) :=
  unifExpect f (fun b => averaged (circuit b) (start b) (queries b))

/-- The loss is averaged under the specified classical distribution.
It vanishes when both conditional preparations agree. -/
def loss (f : Ω → B) :=
  unifExpect f (fun b => normQ ((start b).val - (other b).val))

omit [Fintype B] [Nonempty Y] in
theorem loss_self (f : Ω → B) : loss start start f = 0 := by
  simp [loss,unifExpect,normQ_zero]

omit [Fintype B] in
theorem auxiliary (f : Ω → B) :
    |observe circuit start queries f - observe circuit other queries f| ≤ loss start other f := by
  unfold observe loss
  exact (Program.abs_avg_sub_le_avg
    (fun ω => averaged (circuit (f ω)) (start (f ω)) (queries (f ω)))
    (fun ω => averaged (circuit (f ω)) (other (f ω)) (queries (f ω)))).trans
      (Program.avg_mono fun ω => averaged_gap _ _ _ _)

theorem contraction [Nonempty Ω] [Nonempty Ω'] (f : Ω → B) (g : Ω' → B) :
    |observe circuit start queries f - observe circuit start queries g| ≤ tvDist f g :=
  abs_unifExpect_sub_le_tvDist f g _ (fun _ => (averaged_bounds _ _ _).1)
    (fun _ => (averaged_bounds _ _ _).2)

theorem with_loss [Nonempty Ω] [Nonempty Ω'] (f : Ω → B) (g : Ω' → B) :
    |observe circuit start queries f - observe circuit other queries g| ≤
      tvDist f g + loss start other g :=
  (abs_sub_le _ (observe circuit start queries g) _).trans
    (add_le_add (contraction circuit start queries f g) (auxiliary circuit start other queries g))

/-- A finite complete record. A missing payload denotes an abort.
The bound on the retry counter is arbitrary. Metadata may include
lengths, timing buckets, public coins and all other observations. -/
abbrev Report (Payload Metadata : Type*) (retryLimit : ℕ) :=
  Option Payload × Metadata × Fin (retryLimit + 1)

/-- Different seed spaces are allowed. The law must agree on the
whole classical record for each public view, including joint
correlations among all its components. -/
def SameLaw {A U U' : Type*} [Fintype U] [Fintype U'] (wrap : A → U → B)
    (wrap' : A → U' → B) := ∀ a b, unifMass (wrap a) b = unifMass (wrap' a) b

omit [Nonempty Y] in
theorem same_input {A U U' : Type*} [Fintype U] [Fintype U'] {wrap : A → U → B}
    {wrap' : A → U' → B} (joint : SameLaw wrap wrap') (f : Ω → A) :
    observe circuit start queries (wrapped wrap f) = observe circuit start queries (wrapped wrap' f) :=
  unifExpect_eq_of_unifMass_eq
    (unifMass_prod_congr (fun ω => wrap (f ω)) (fun ω => wrap' (f ω))
      (fun ω => joint (f ω))) _

end Cryptix.CertiAkita.BlindedHop.Observer

import CryptixProofs.CertiAkita.DirectControlDraw
import CryptixProofs.CertiAkita.DirectControlJudge

/-!
# Redirecting an entire preparation and its admission reader

The circuit receives the old answer as a retained work label.
It implements the specified substitution whenever that label
agrees with the primary table. The proof covers every query in
the verifier as well as every coherent query in the preparation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

variable {I J α : Type} {q : ℕ} {P : Law I α}

theorem Can.route (has : Can q P) (index : J → I)
    (key : J → Space) (old value : J → Digest64) :
    ∃ T : Law J α, Can q T ∧
      ∀ j (H : Hash), old j = H (key j) → ∀ f,
        T j H f = P (index j) (Function.update H (key j) (value j)) f := by
  obtain ⟨M,rfl⟩ := has
  let D : Machine J α q := {
    mem := M.mem
    finite := M.finite
    circuit := fun j => redirect (M.circuit (index j)) (key j) (old j) (value j)
    calls := fun j => (redirect_calls ..).trans (M.calls (index j))
    read := fun j => M.read (index j)
  }
  refine ⟨D.law,⟨D,rfl⟩,?_⟩
  intro j H correct f
  simp only [D,Machine.law,correct,redirect_expect]

abbrev Site (a : Profile) := Ticket a × Index a
abbrev Pick (a : Profile) := Site a × Digest64
abbrev Reply (W : Type) := Digest64 × W

def trial (a : Profile) : Law (Site a) Digest64 := fun _ H => expect uniform H

theorem trial_can (a : Profile) : Can 0 (trial a) :=
  Can.strategy (fun _ => uniform) (fun _ => uniform_calls)

theorem trial_run {a : Profile} (i : Site a) (H : Hash) (f : Digest64 → ℝ) :
    trial a i H f = ∑ y : Digest64, (1/(Fintype.card Digest64 : ℝ)) * f y := by
  simp only [trial,expect_eq,uniform_mass]

theorem Can.mono (ok : Can q P) (i : I) (H : Hash) {f g : α → ℝ} (le : ∀ x, f x ≤ g x) :
    P i H f ≤ P i H g := by
  obtain ⟨M,rfl⟩ := ok
  unfold Machine.law expect
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le _) (sq_nonneg _)

end Cryptix.CertiAkita.Direct.Control

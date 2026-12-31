import CryptixProofs.CertiAkita.ShellCostPhysical

/-!
# Independent measured starts with one recorded response each

For a terminal response there is no need to invert either circuit.
The product formula describes two fresh starts on a common fixed
oracle, with the specified slots, selected address and digest. Both
address weights appear. No independence of two measurements on one
state is asserted.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram (Slot euclidean state_factor state_mass)
open Quantum.DistinctProbe (select)
open scoped Classical

variable {p : Plan} {B W : Type} [Fintype W] {R : Lane p → Type}
  (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  (value : ∀ x, B → R x) (A : Qrom.Prover (Lane p) Digest64 W)
  (Q Nv : ℕ) (j k : Slot Q) (x : Lane p) (d : Digest64) (a b : R x)

def single : Script p W (W × Scratch p Nv) :=
  .seq (beginning packet choose A Q j x)
    (forward packet choose test (fun _ => value x) A Q Nv j x d a)

theorem single_calls :
    (single packet choose test value A Q Nv j x d a).calls = Q + Nv := by
  rw [single,Script.calls,beginning_calls,forward_calls,← Nat.add_assoc,split_calls]

theorem single_realizes :
    Realizes p (single packet choose test value A Q Nv j x d a) (Q + Nv) :=
  (single_calls packet choose test value A Q Nv j x d a) ▸
    (single packet choose test value A Q Nv j x d a).realizes

theorem independent_calls :
    (single packet choose test value A Q Nv j x d a).calls +
      (single packet choose test value A Q Nv k x d b).calls = 2 * (Q + Nv) := by
  rw [single_calls,single_calls,two_mul]

variable (H : ShellTicket.Table p) (budget : ∀ t, (test t).QueryBound Nv)
include budget

theorem single_mass :
    ‖(single packet choose test value A Q Nv j x d a).eval H (euclidean A.init)‖^2 =
      ShellTicket.weight p packet choose A Q H j x *
        ‖select (continuation p packet A Q H j x) (pass p choose (predicate test) H x)
          (fun _ => value x) d a (start p packet choose A Q H j x)‖^2 := by
  rw [single,Script.seq_apply,beginning_eval,
    forward_sq packet choose test (fun _ => value x) A Q Nv j x d a H budget,
    state_factor A Qrom.xor Q (choose ∘ packet) H j x]
  unfold Quantum.DistinctProbe.select
  rw [Quantum.Strategy.accept_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),mul_pow,state_mass]
  rfl

theorem independent_mass :
    ‖(single packet choose test value A Q Nv j x d a).eval H (euclidean A.init)‖^2 *
      ‖(single packet choose test value A Q Nv k x d b).eval H (euclidean A.init)‖^2 =
      (ShellTicket.weight p packet choose A Q H j x *
        ShellTicket.weight p packet choose A Q H k x) *
      (‖select (continuation p packet A Q H j x) (pass p choose (predicate test) H x)
          (fun _ => value x) d a (start p packet choose A Q H j x)‖^2 *
       ‖select (continuation p packet A Q H k x) (pass p choose (predicate test) H x)
          (fun _ => value x) d b (start p packet choose A Q H k x)‖^2) := by
  rw [single_mass packet choose test value A Q Nv j x d a H budget,
    single_mass packet choose test value A Q Nv k x d b H budget, mul_mul_mul_comm]

end Cryptix.CertiAkita.Shallow.ShellCost

import CryptixProofs.CertiAkita.ShellCost
import CryptixProofs.CertiAkita.ShellReadout

/-!
# Total probability of the counted response scripts

Sum the unnormalized script outputs over the measured address and
the two recorded responses. The slot, original scalar oracle and two
fresh digests use the same averages as the interactive reduction.
No normalized input is prepared separately for either invocation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket Fp128.UnitShell
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram (Slot euclidean)
open Quantum.DistinctProbe (both pair)
open scoped Classical

variable {p : Plan} {W B : Type} [Fintype W] {R : Lane p → Type}
  (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  (value : ∀ x, B → R x)
  (A : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ)

/-- Record only the response at the measured lane. Optionally restore
the original workspace after the second projection. -/
def result (restore : Bool) (H : ShellTicket.Table p) (j : Slot Q) (x : Lane p)
    (d e : Digest64) (a b : R x) :=
  let answer := fun _ : Digest64 => value x
  if restore then
    ‖(runBoth packet choose test answer A Q Nv j x d e a b).eval H (euclidean A.init)‖^2
  else
    ‖(runLast packet choose test answer A Q Nv j x d e a b).eval H (euclidean A.init)‖^2

theorem result_eq (budget : ∀ b, (test b).QueryBound Nv)
    (restore : Bool) (H : ShellTicket.Table p) (j : Slot Q) (x : Lane p)
    (d e : Digest64) (a b : R x) :
    result packet choose test value A Q Nv restore H j x d e a b =
      ShellTicket.weight p packet choose A Q H j x *
        ‖pair (continuation p packet A Q H j x) (pass p choose (predicate test) H x)
          (fun _ => value x) d e (start p packet choose A Q H j x) a b‖^2 := by
  cases restore
  · exact terminal_pair packet choose test (fun _ => value x) A Q Nv j x d e a b H budget
  · exact weighted_pair packet choose test (fun _ => value x) A Q Nv j x d e a b H budget

variable [∀ x, Fintype (R x)]

def success (restore : Bool) :=
  avg fun H : ShellTicket.Table p => avg fun j : Slot Q =>
    ∑ x : Lane p, both fun d e : Digest64 =>
      if slot (atSite p x.1) d = slot (atSite p x.1) e then 0
      else ∑ a, ∑ b, result packet choose test value A Q Nv restore H j x d e a b

theorem success_eq (budget : ∀ b, (test b).QueryBound Nv) (restore : Bool) :
    success packet choose test value A Q Nv restore =
      mean p packet choose A Q (answers p choose (predicate test) value) := by
  unfold success mean atSlot
  refine congrArg avg (funext fun H => congrArg avg (funext fun j => ?_))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [answers, Quantum.DistinctProbe.recorded, ← Quantum.DistinctProbe.mul]
  apply congrArg both
  funext d e
  split
  · rw [mul_zero]
  · rw [Quantum.DistinctProbe.two,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ =>
      result_eq packet choose test value A Q Nv budget restore H j x d e a b

theorem same_probability (budget : ∀ b, (test b).QueryBound Nv) :
    success packet choose test value A Q Nv true =
      success packet choose test value A Q Nv false := by
  rw [success_eq packet choose test value A Q Nv budget,
    success_eq packet choose test value A Q Nv budget]

end Cryptix.CertiAkita.Shallow.ShellCost

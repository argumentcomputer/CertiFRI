import CryptixProofs.CertiAkita.ShellCostBlock

/-!
# Cost and probability of exact block recovery

Each verifier coherently runs the extra test and checks the selected
response against its public rows. Once both measurements are complete,
the block is materialized by one further read of the selected window.
Equality with the supplied block is the external scoring condition.
The script takes the public heights but does not read the source table.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket Fp128.UnitShell
open Cryptix.CertiFRI.Oracle.Program (avg)
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram (Slot)
open Quantum.DistinctProbe (both)
open scoped Classical

variable {B W : Type} [Fintype W] (p : Plan) (rows : ∀ v, Rows (atSite p v))
  (src : ∀ v, Supply (rows v)) (limits : Site p → ℕ)
  (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : ∀ x : Lane p, B → (rows x.1).Value) (packet : W → B)
  (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)

/-- Probability computed on actual script outputs. Distinctness is
checked on decoded slots, allowing multiple digests per slot. -/
def exactScore (Nv : ℕ) (restore : Bool) :=
  let test := rowCheck p rows (heights p rows src) choose extra value
  avg fun H : ShellTicket.Table p => avg fun j : Slot Q =>
    ∑ x : Lane p, both fun d e : Digest64 =>
      if slot (atSite p x.1) d = slot (atSite p x.1) e then 0
      else ∑ a, ∑ b, if scored p rows src x d e a b H then
          result packet choose test value A Q Nv restore H j x d e a b
        else 0

variable {N M : ℕ} (budget : ∀ b, (extra b).QueryBound N)
  (width : ∀ v, (rows v).m ≤ M)

include budget width in
theorem exact_mass (restore : Bool) :
    exactScore p rows src choose extra value packet A Q (N+M) restore =
      mean p packet choose A Q (exactBlock p rows src choose (predicate extra) value) := by
  unfold exactScore mean atSlot
  refine congrArg avg (funext fun H => congrArg avg (funext fun j => ?_))
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [exactBlock]
  rw [← Quantum.DistinctProbe.mul]
  apply congrArg both
  funext d e
  split
  · rw [mul_zero]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have cost := rowCheck_budget p rows (heights p rows src) choose extra value budget width
    rw [scored_iff,result_eq packet choose _ value A Q (N+M) cost,rowCheck_eq,mul_ite,mul_zero]

include budget width in
theorem fs_to_exact (restore : Bool) :
    let V := predicate (rowCheck p rows (heights p rows src) choose extra value)
    let accepted := Qrom.probability A Qrom.xor Q (event p packet V)
    let matrixTerm := Qrom.probability A Qrom.xor Q (matrix p rows src choose value packet)
    (max 0 (accepted - matrixTerm - factor Q * rate))^3 ≤
      (factor Q)^3 * exactScore p rows src choose extra value packet A Q (N+M) restore := by
  dsimp only
  rw [rowCheck_eq,exact_mass p rows src choose extra value packet A Q budget width]
  exact ShellTicket.fs_to_exact ..

variable (Nv : ℕ) (restore : Bool) (H : ShellTicket.Table p) (j : Slot Q)
  (x : Lane p) (d e : Digest64) (a b : (rows x.1).Value)

def charge :=
  let test := rowCheck p rows limits choose extra value
  let answer := fun _ : Digest64 => value x
  let cost := if restore then (runBoth packet choose test answer A Q Nv j x d e a b).calls
    else (runLast packet choose test answer A Q Nv j x d e a b).calls
  cost + (OracleReplay.trace (keys p H) (materialize p rows x d e a b)).length

theorem charge_eq :
    charge p rows limits choose extra value packet A Q Nv restore H j x d e a b =
      (if restore then full Q Nv j else terminal Q Nv j) + (rows x.1).m := by
  simp only [charge,runBoth_calls,runLast_calls,materialize_calls]

include width in
theorem charge_le (n : ℕ) :
    charge p rows limits choose extra value packet A Q (n+M) restore H j x d e a b ≤
      (if restore then 4 else 3) * (Q + (n+M)) + M := by
  rw [charge_eq]
  apply Nat.add_le_add _ (width x.1)
  split
  · exact full_le ..
  · exact terminal_le ..

end Cryptix.CertiAkita.Shallow.ShellCost

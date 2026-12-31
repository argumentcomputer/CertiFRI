import CryptixProofs.CertiAkita

/-!
# Client of the single-lane reduction with unknown source

The bound is disjunctive. It does not treat the successful extraction
of a modular block as a contradiction, nor does it bound the mass of
rare addresses or discharge a computational assumption.
-/

noncomputable section
namespace CertiAkitaShellCheck

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open ShellTicket ShellCost
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

set_option exponentiation.threshold 1024

private theorem cases_of_bound {a b x y : ℝ} {P : Prop}
    (h : x ≤ a → y ≤ b → P) : P ∨ a < x ∨ b < y := by
  rcases le_or_gt x a with hx | hx
  · rcases le_or_gt y b with hy | hy
    · exact .inl (h hx hy)
    · exact .inr (.inr hy)
  · exact .inr (.inl hx)

theorem alternatives {B W : Type} [Fintype W] (p : Plan)
    (rows : ∀ v, Rows (atSite p v)) (limits : Site p → ℕ)
    (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
    (value : ∀ x : Lane p, B → (rows x.1).Value) (packet : W → B)
    (A : Qrom.Prover (Lane p) Digest64 W) (Q N M : ℕ)
    (aux : ∀ b, (extra b).QueryBound N) (width : ∀ v, (rows v).m ≤ M)
    (restore : Bool) (τ : ℝ) (ht : 0 < τ) :
    let test := rowCheck p rows limits choose extra value
    let accepted := Qrom.probability A Qrom.xor Q (event p packet (predicate test))
    let recovery := trials p rows limits choose extra value packet A Q (N+M) restore
    let witnesses := evidence p rows limits choose extra value packet A Q (N+M)
    accepted ≤ 3/128 * (((Q+1:ℕ):ℝ) / 2^128)^2 ∨
      rate^3 < recovery ∨ τ * rate^2 < τ * light packet choose test A Q τ + witnesses := by
  intro test accepted recovery witnesses
  refine cases_of_bound fun small low => ?_
  have bound := rowCheck_budget p rows limits choose extra value aux width
  have pos : 0 ≤ rate := by unfold rate; positivity
  have h := ShellCost.unknown p rows limits choose extra value packet A Q
    (N+M) bound restore ht pos pos low small
  exact h.trans (by linarith only [slot_budget Q])

#print axioms alternatives
#print axioms ShellCost.trials_eq
#print axioms ShellCost.evidence_eq
#print axioms ShellCost.charge_le
#print axioms ShellCost.independent_calls
#print axioms ShellCost.Script.realizes
#print axioms ShellCost.fs_to_exact
#print axioms ShellTicket.at_64

end CertiAkitaShellCheck

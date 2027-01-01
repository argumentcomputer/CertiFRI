import CryptixProofs.CertiAkita.DirectForkBudgetLaw

/-!
# Per-history support and physical query bound

All branches of nonzero mass obey the corrected measurement and
verification conditions, including every unsuccessful retry. Each
history uses the selected anchor seed throughout.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail.Budget

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (xor)
open ExtractMeter (Strategy keyWidth refreshTicks Refresh)
open Meter (Step Cost)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind trace_length_le)
open Shallow.ShellAdvantage.Shared (count)
open scoped Classical

variable {W Z : Type} [Fintype W] (C : Strategy W) (verify : Verify W Z)
    (passes : W → Z → Prop) {a : Profile} (H : Hash) (d : Digest64) {R : ℕ}
    (t : Delays a R) (w : W) (zs : Replies W a)
variable (earlier : Misses W t)

def attempts : History W t := fun i j =>
  if h : j.val < (t i).val then earlier i ⟨j.val,h⟩ else zs i

theorem atom_possible (i : Index a) (z : Digest64 × W) (nz : atom C d H i z ≠ 0) :
    possible C H d i z := by
  rw [possible_iff]
  refine lt_of_le_of_ne (observed_nn ..) fun zero => nz ?_
  rw [atom,corrected_mass,← zero,zero_div]

attribute [local irreducible] atom possible

theorem stopped (P : W → Hash → Prop)
    (implements : ∀ x G, P x G ↔ passes x ((verify x).run G))
    (nz : paths C d P H t w zs earlier ≠ 0) :
    count t ≤ R ∧ Ran C verify passes H d t w zs (attempts t zs earlier) := by
  have pass (i : Index a) (z : Digest64 × W) :
      passed verify passes H d i z ↔ accepted d P H i z := by
    rw [passed,accepted,redirect_run,implements]
  unfold paths at nz
  split at nz
  · next fit =>
    have base := left_ne_zero_of_mul nz
    have acceptedBase := Extract.anchor_ok C.prover C.calls P H w base
    refine ⟨fit,?_,(implements _ _).mp acceptedBase,?_⟩
    · rw [Attempts.original_eq]
      rw [observed_anchor _ _ acceptedBase] at base
      exact lt_of_le_of_ne (observed_nn ..) base.symm
    intro i j
    have term := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) i (Finset.mem_univ i)
    by_cases live : j.val < (t i).val
    · let idx : Fin (t i).val := ⟨j.val,live⟩
      have failedAt := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul term) idx (Finset.mem_univ _)
      unfold failed at failedAt
      split at failedAt
      · exact False.elim (failedAt rfl)
      · next no =>
        simp only [attempts,dite_eq_left live,ite_eq_right (Nat.ne_of_lt live)]
        exact ⟨atom_possible C H d i (earlier i idx) failedAt,fun yes => no ((pass _ _).mp yes)⟩
    · have last : j.val = (t i).val := by omega
      have success := right_ne_zero_of_mul term
      rw [fresh_atom] at success
      split at success
      · next yes =>
        simp only [attempts,dite_eq_right live,ite_eq_left last]
        exact ⟨atom_possible C H d i (zs i) success,trivial,(pass _ _).mpr yes⟩
      · exact False.elim (success rfl)
  · exact False.elim (nz rfl)

theorem paths_budget (P : W → Hash → Prop)
    (implements : ∀ x G, P x G ↔ passes x ((verify x).run G))
    (nz : paths C d P H t w zs earlier ≠ 0)
    {L : ℕ} (bound : ∀ x, (verify x).QueryBound (1592+L)) :
    Ran C verify passes H d t w zs (attempts t zs earlier) ∧
      historyCalls C verify H d t w (attempts t zs earlier) ≤ (1+R)*(C.calls+1592+L) + width a := by
  have ok := stopped C verify passes H d t w zs earlier P implements nz
  exact ⟨ok.2,history_bound C verify H d t w _ bound ok.1⟩

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget

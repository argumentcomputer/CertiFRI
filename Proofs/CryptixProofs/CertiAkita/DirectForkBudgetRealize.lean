import CryptixProofs.CertiAkita.DirectForkBudgetHistory

/-!
# Realizing a supported family on the original oracle

An implementation premise identifies the verifier's returned
value with the acceptance predicate. For a positive family weight
the anchor can be measured on the unmodified tape. Each retained
word can be measured on the corrected tape. One possible history
uses the old cached digest on every earlier failed attempt. This
witness of support is separate from the distribution of failures.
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

def passed (i : Index a) (z : Digest64 × W) :=
  changed H d i z.1 = true ∧
    passes z.2 ((redirect (correction H d i z.1) (verify z.2)).run H)

def possible (i : Index a) (z : Digest64 × W) :=
  0 < ∑ x : Space, ∑ y : Digest64, ‖corrected H d i z.1 C (x,y,z.2)‖^2

def Ran (history : History W t) :=
  (0 < ∑ x : Space, ∑ y : Digest64, ‖Attempts.original C H (x,y,w)‖^2) ∧
  passes w ((verify w).run H) ∧
  ∀ i j,
    let z := history i j
    possible C H d i z ∧
      if j.val = (t i).val then z = zs i ∧ passed verify passes H d i z
      else ¬passed verify passes H d i z

def exampleHistory : History W t := fun i j =>
  if j.val = (t i).val then zs i else (H (addr d i),w)

omit [Fintype W] in
theorem passed_iff (i : Index a) (z : Digest64 × W) :
    passed verify passes H d i z ↔
      QuadShell.draw z.1 ≠ QuadShell.draw (H (addr d i)) ∧
      passes z.2 ((verify z.2).run (replace H d i z.1)) := by
  rw [passed,changed_iff,redirect_run]

theorem possible_iff (i : Index a) (z : Digest64 × W) :
    possible C H d i z ↔ 0 < observed C.prover C.calls (replace H d i z.1) z.2 := by
  rw [possible,corrected_mass]

theorem realize (P : W → Hash → Prop)
    (implements : ∀ x G, P x G ↔ passes x ((verify x).run G))
    (ok : Supported a d P H w zs) (live : Measured C.prover C.calls a d H w zs) :
    Ran C verify passes H d t w zs (exampleHistory H d t w zs) := by
  refine ⟨?_,(implements w H).mp ok.1,?_⟩
  · rw [Attempts.original_eq]
    exact live.1
  intro i j
  dsimp only [exampleHistory]
  by_cases last : j.val = (t i).val
  · rw [ite_eq_left last,ite_eq_left last,possible_iff,passed_iff]
    have change := (ok.2 i).2.1
    rw [replace_at] at change
    exact ⟨live.2 i,rfl,change,(implements _ _).mp (ok.2 i).1⟩
  · rw [ite_eq_right last,ite_eq_right last,possible_iff,passed_iff]
    simp only [replace,Function.update_eq_self,ne_eq,not_true_eq_false,false_and,not_false_eq_true,
      and_true]
    exact live.1

theorem supported_budget (P : W → Hash → Prop) (seed : Selector W)
    (implements : ∀ x G, P x G ↔ passes x ((verify x).run G))
    (nz : selectedWeight C.prover C.calls a seed P R H t w zs ≠ 0)
    {L : ℕ} (bound : ∀ x, (verify x).QueryBound (1592+L)) :
    ∃ history : History W t,
      Ran C verify passes H (seed w H) t w zs history ∧
      historyCalls C verify H (seed w H) t w history ≤ (1+R)*(C.calls+1592+L) + width a := by
  have positive := lt_of_le_of_ne (weight_nn C.prover C.calls a (seed w H)
    (atSeed seed P (seed w H)) H t w zs) (Ne.symm nz)
  obtain ⟨fit,ok,live⟩ := (weight_positive ..).mp positive
  exact ⟨_,realize C verify passes H (seed w H) t w zs P implements
    ((matched_iff ..).mp ok).1 live,history_bound C verify H _ t w _ bound fit⟩

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget

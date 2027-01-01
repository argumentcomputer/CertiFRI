import CryptixProofs.CertiAkita.DirectForkBudgetVerifier

/-!
# Calls on a realized ragged history

There is one original preparation, one read per cached lane, and
one fresh corrected preparation plus a verifier for each attempt.
The query bound is uniform over all failed words and replacements.
The verifier may stop early and use a different number of reads
on every preparation.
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

abbrev Verify (W Z : Type) := W → Program Z

abbrev History (W : Type) {a : Profile} {R : ℕ} (t : Delays a R) :=
  ∀ i : Index a, Fin ((t i).val+1) → Digest64 × W

variable {W Z : Type} [Fintype W] (C : Strategy W) (verify : Verify W Z)
    {a : Profile} (H : Hash) (d : Digest64) {R : ℕ}
    (t : Delays a R) (w : W) (zs : Replies W a)

def attemptCalls (i : Index a) (z : Digest64 × W) :=
  C.calls + (trace H (redirect (correction H d i z.1) (verify z.2))).length

def historyCalls (attempts : History W t) :=
  C.calls + (trace H (verify w)).length +
    (trace H (prefetch d (width a))).length +
    ∑ i, ∑ j, attemptCalls C verify H d i (attempts i j)

def queryCap (C : Strategy W) (a : Profile) (R L : ℕ) :=
  (1+R) * (C.calls+1592+L) + width a

omit [Fintype W] in
theorem attempt_bound {L : ℕ} (bound : ∀ x, (verify x).QueryBound (1592+L))
    (i : Index a) (z : Digest64 × W) :
    attemptCalls C verify H d i z ≤ C.calls+1592+L := by
  rw [attemptCalls,Nat.add_assoc]
  exact Nat.add_le_add_left (trace_length_le H _ (redirect_bound _ _ (bound z.2))) _

omit [Fintype W] in
theorem history_bound (attempts : History W t) {L : ℕ}
    (bound : ∀ x, (verify x).QueryBound (1592+L)) (fit : count t ≤ R) :
    historyCalls C verify H d t w attempts ≤ queryCap C a R L := by
  rw [historyCalls,prefetch_count,queryCap]
  refine work a R t (fun i j => attemptCalls C verify H d i (attempts i j)) fit ?_
    (fun i _ => attempt_bound C verify H d bound i _)
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (trace_length_le H _ (bound w)) _

omit [Fintype W] in
theorem history_exact (attempts : History W t) :
    historyCalls C verify H d t w attempts =
      (1+count t) * C.calls + width a + (trace H (verify w)).length +
        ∑ i, ∑ j, (trace (replace H d i (attempts i j).1) (verify (attempts i j).2)).length := by
  simp only [historyCalls,attemptCalls,redirect_count,prefetch_count,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [add_mul,one_mul,count,Finset.sum_mul]
  ac_rfl

theorem selected_history_bound (P : W → Hash → Prop) (seed : Selector W)
    (nz : selectedWeight C.prover C.calls a seed P R H t w zs ≠ 0)
    (attempts : History W t) {L : ℕ} (bound : ∀ x, (verify x).QueryBound (1592+L)) :
    historyCalls C verify H (seed w H) t w attempts ≤ queryCap C a R L :=
  history_bound C verify H (seed w H) t w attempts bound
    (selected_support C.prover C.calls a seed P R H t w zs nz).1

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget

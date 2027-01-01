import CryptixProofs.CertiAkita.DirectControlDrawUniform
import CryptixProofs.CertiAkita.DirectControlDrawCorrect

/-!
# One-address substitution in the metered query experiment

Each physical call is followed by the same compiled correction
before the next gate block. The last block includes the correction
for the last query. The initial state and the number of oracle calls
are unchanged. All swaps appear in the charged tape.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Fork.Tail (observed)
open Meter (Circuit)
open Draw (correction correction_run correction_length)

variable {W : Type} [Fintype W]

def redirect (C : Strategy W) (z : Space) (old fresh : Digest64) : Strategy W where
  initial := C.initial
  calls := C.calls
  blocks k := if k.val = 0 then C.blocks k else correction z old fresh ++ C.blocks k

theorem redirect_calls (C : Strategy W) (z : Space) (old fresh : Digest64) :
    (redirect C z old fresh).calls = C.calls := rfl

theorem redirect_zero (C : Strategy W) (z : Space) (old fresh : Digest64) :
    (redirect C z old fresh).block 0 = C.block 0 := by
  simp only [Circuit.block,redirect,dite_eq_left (Nat.zero_lt_succ C.calls),ite_true]

theorem redirect_step (C : Strategy W) (z : Space) (old fresh : Digest64)
    {k : ℕ} (live : k < C.calls) :
    (redirect C z old fresh).block (k+1) = correction z old fresh ++ C.block (k+1) := by
  simp only [Circuit.block,redirect,dite_eq_left (Nat.succ_lt_succ live),
    Nat.succ_ne_zero,ite_false]

theorem redirect_state (C : Strategy W) (z : Space) (fresh : Digest64) (H : Hash)
    (k : ℕ) (live : k ≤ C.calls) :
    after (redirect C z (H z) fresh) H k = after C (Function.update H z fresh) k := by
  induction k with
  | zero =>
    rw [after,after,before_zero,before_zero,redirect_zero]
    rfl
  | succ k ih =>
    rw [after_succ,after_succ,redirect_step _ _ _ _ live,Meter.Block.append,
      ih (Nat.le_of_succ_le live),correction_run]

theorem redirect_final (C : Strategy W) (z : Space) (fresh : Digest64) (H : Hash) :
    after (redirect C z (H z) fresh) H (redirect C z (H z) fresh).calls =
      after C (Function.update H z fresh) C.calls :=
  redirect_state C z fresh H C.calls le_rfl

theorem redirect_mass (C : Strategy W) (z : Space) (fresh : Digest64) (H : Hash) (w : W) :
    observed (redirect C z (H z) fresh).prover (redirect C z (H z) fresh).calls H w =
      observed C.prover C.calls (Function.update H z fresh) w := by
  have eq := redirect_final C z fresh H
  rw [final_state,final_state] at eq
  simp only [observed,eq]

theorem redirect_expect (C : Strategy W) (z : Space) (fresh : Digest64)
    (H : Hash) (f : W → ℝ) :
    expect (redirect C z (H z) fresh) H f = expect C (Function.update H z fresh) f := by
  simp only [expect_eq,redirect_mass]

theorem redirect_length (C : Strategy W) (z : Space) (old fresh : Digest64) :
    (redirect C z old fresh).tape.length =
      C.tape.length + C.calls * (correction (W:=W) z old fresh).length := by
  have steps : (∑ i ∈ Finset.range C.calls, ((redirect C z old fresh).block (i+1)).length) =
      ∑ i ∈ Finset.range C.calls, ((correction (W:=W) z old fresh).length +
        (C.block (i+1)).length) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [redirect_step _ _ _ _ (Finset.mem_range.mp hi),List.length_append]
  simp only [Circuit.tape_length,redirect_calls,Finset.sum_range_succ',redirect_zero,
    steps,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  omega

theorem redirect_length_le (C : Strategy W) (z : Space) (old fresh : Digest64) :
    (redirect C z old fresh).tape.length ≤
      C.tape.length + C.calls * (Fintype.card Digest64 * Fintype.card W) := by
  rw [redirect_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (correction_length _ _ _)) _

end Cryptix.CertiAkita.Direct.Control

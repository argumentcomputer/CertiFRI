import CryptixProofs.CertiAkita.DirectControlSupportTape
import CryptixProofs.CertiAkita.DirectControlProgram

/-!
# The size of a classical readout after one fixed tape

A deterministic readout can merge basis labels. Every value with
positive mass has at least one occupied label mapping to it. The
bound holds for each individual oracle, including preparations
that make additional calls or retain auxiliary work registers.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Support

open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Fork.Tail (observed)
open Qrom (xor)

variable {W A I : Type} [Fintype W] [DecidableEq A]

def outputs (C : Strategy W) (H : Hash) (read : W → A) : Finset A :=
  (occupied (after C H C.calls)).image fun t => read t.2.2

theorem outputs_card (C : Strategy W) (H : Hash) (read : W → A) :
    (outputs C H read).card ≤ 1 + mixes C.tape := by
  rw [outputs,finish]
  exact Finset.card_image_le.trans (circuit_bound C xor H)

theorem has_output (C : Strategy W) (H : Hash) (read : W → A) (a : A)
    (positive : 0 < expect C H (fun w => if read w = a then 1 else 0)) :
    a ∈ outputs C H read := by
  by_contra absent
  apply positive.ne'
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hit : read t.2.2 = a
  · have zero : after C H C.calls t = 0 := by
      by_contra nonzero
      exact absent (Finset.mem_image.mpr ⟨t,(occupied_iff _ _).mpr nonzero,hit⟩)
    rw [zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
  · simp only [ite_eq_right hit,mul_zero]

theorem projected [Fintype A] (C : Strategy W) (H : Hash) (read : W → A)
    (all : ∀ a, 0 < expect C H (fun w => if read w = a then 1 else 0)) :
    Fintype.card A ≤ 1 + mixes C.tape := by
  have covered : Finset.univ ⊆ outputs C H read := fun a _ => has_output C H read a (all a)
  exact (Finset.card_le_card covered).trans (outputs_card C H read)

theorem work_card (C : Strategy W) (H : Hash)
    (all : ∀ w, 0 < observed C.prover C.calls H w) :
    Fintype.card W ≤ 1 + mixes C.tape := by
  classical
  apply projected C H id
  intro w
  change 0 < expect C H (fun z => if z = w then 1 else 0)
  rw [expect_flag]
  exact all w

theorem machine_card [Fintype A] {q : ℕ} (M : Machine I A q) (i : I) (H : Hash)
    (all : ∀ a, 0 < M.law i H (fun y => if y = a then 1 else 0)) :
    Fintype.card A ≤ 1 + mixes (M.circuit i).tape :=
  projected (M.circuit i) H (M.read i) all

theorem machine_length [Fintype A] {q : ℕ} (M : Machine I A q) (i : I) (H : Hash)
    (all : ∀ a, 0 < M.law i H (fun y => if y = a then 1 else 0)) :
    Fintype.card A + q ≤ 1 + (M.circuit i).tape.length := by
  have support := machine_card M i H all
  have count := mixes_calls_le (M.circuit i).tape
  rw [Meter.Circuit.tape_calls,M.calls] at count
  omega

end Cryptix.CertiAkita.Direct.Control.Support

import CryptixProofs.CertiAkita.DirectControlDrawTree
import CryptixProofs.CertiAkita.DirectControlState

/-!
# A zero-call uniform sampler for all 512 digest bits

The query registers stay at a fixed basis label. Every Hadamard in
the preparation is an addressed two-level gate on the joint basis.
The count reflects that gate convention, charging one mix for each
new occupied work label.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Fork.Tail (observed)
open Meter (Word Circuit Step)
open scoped Classical

namespace Draw

variable {W : Type} {n : ℕ}

def fixedKey : Space := ⟨"IX.Akita.PLane03".toUTF8,.empty,rfl,by decide⟩

def label (code : Word n ≃ W) : Word n ↪ Reg W where
  toFun x := (fixedKey,Digest64.zero,code x)
  inj' := fun _ _ h => code.injective (congrArg (fun s : Reg W => s.2.2) h)

def sampler (code : Word n ≃ W) : Strategy W where
  initial := label code (origin n)
  calls := 0
  blocks := fun _ => tree n (label code)

theorem sampler_calls (code : Word n ≃ W) : (sampler code).calls = 0 := rfl

theorem sampler_block (code : Word n ≃ W) :
    (sampler code).block 0 = tree n (label code) := by
  rw [Circuit.block,dite_eq_left (show 0 < (sampler code).calls+1 by rw [sampler_calls];decide)]
  rfl

theorem sampler_count (code : Word n ≃ W) : (sampler code).tape.length + 1 = 2^n := by
  rw [Circuit.tape,sampler_calls,Circuit.partialTape,List.nil_append,sampler_block,
    Step.gates,List.length_map,tree_count]

theorem sampler_amplitude (code : Word n ≃ W) (H : Hash) (x : Space) (y : Digest64) (w : W) :
    after (sampler code) H (sampler code).calls (x,y,w) =
      if x = fixedKey ∧ y = Digest64.zero then amplitude n 1 else 0 := by
  rw [sampler_calls,after,before_zero,sampler_block]
  by_cases ok : x = fixedKey ∧ y = Digest64.zero
  · rw [ite_eq_left ok]
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨i,rfl⟩ := code.surjective w
    have start (j : Word n) : (sampler code).init (label code j) =
        if j = origin n then 1 else 0 := by
      simp only [Circuit.init,show (sampler code).initial = label code (origin n) from rfl,
        (label code).injective.eq_iff]
    exact tree_value n (label code) (sampler code).init 1 start i
  · have away (i : Word n) : (x,y,w) ≠ label code i := by
      intro h
      exact ok ⟨(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1⟩
    rw [ite_eq_right ok,tree_outside _ _ _ _ away,Circuit.init,
      show (sampler code).initial = label code (origin n) from rfl,
      ite_eq_right (away (origin n))]

theorem amplitude_sq (n : ℕ) (c : ℂ) : ‖amplitude n c‖^2 = ‖c‖^2 / (2:ℝ)^n := by
  induction n generalizing c with
  | zero => rw [amplitude,pow_zero,div_one]
  | succ n ih =>
    rw [amplitude,ih,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by norm_num),div_div,pow_succ' (2:ℝ) n]

theorem word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by
  change Fintype.card (Fin n → Bool) = _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem sampler_mass [Fintype W] (code : Word n ≃ W) (H : Hash) (w : W) :
    observed (sampler code).prover (sampler code).calls H w =
      1/(Fintype.card W : ℝ) := by
  rw [observed,← final_state]
  simp only [sampler_amplitude]
  rw [Finset.sum_eq_single_of_mem fixedKey (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem Digest64.zero (Finset.mem_univ _)]
    · rw [ite_eq_left ⟨rfl,rfl⟩,amplitude_sq,norm_one,one_pow,← Fintype.card_congr code,
        word_card,Nat.cast_pow,Nat.cast_ofNat]
    · intro y _ ne
      rw [ite_eq_right (fun e => ne e.2),norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · intro x _ ne
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right (fun e => ne e.1),norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]


def full {W : Type} [Fintype W] (n : ℕ) (size : Fintype.card W = 2^n) : Strategy W :=
  sampler (Fintype.equivOfCardEq ((word_card n).trans size.symm))

theorem full_calls [Fintype W] (size : Fintype.card W = 2^n) :
    (full n size).calls = 0 := sampler_calls _

theorem full_length [Fintype W] (size : Fintype.card W = 2^n) :
    (full n size).tape.length + 1 = Fintype.card W :=
  (sampler_count (Fintype.equivOfCardEq ((word_card n).trans size.symm))).trans size.symm

theorem full_mass [Fintype W] (size : Fintype.card W = 2^n) (H : Hash) (w : W) :
    observed (full n size).prover (full n size).calls H w = 1/(Fintype.card W : ℝ) :=
  sampler_mass (Fintype.equivOfCardEq ((word_card n).trans size.symm)) H w

end Draw
end Cryptix.CertiAkita.Direct.Control

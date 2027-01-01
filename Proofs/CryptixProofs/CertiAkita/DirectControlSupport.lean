import CryptixProofs.CertiAkita.DirectControlSupportRead
import CryptixProofs.CertiAkita.DirectControlDrawUniform

/-!
# Optimal mix count for exact digest preparation in Meter.Circuit

A run starts in one basis state. One mix here acts on two complete
basis labels. The 512-bit preparation therefore needs at least
2^512 - 1 addressed mixes, even with additional oracle permutations.
The explicit binary-tree sampler reaches that bound. The theorem
is specific to this instruction set and fixed-table experiment.
-/

namespace Cryptix.CertiAkita.Direct.Control.Support

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (blake)
open TraceLine (Hash)
open ExtractMeter (Strategy)
open Fork.Tail (observed)

variable {W I : Type} [Fintype W]

theorem uniform_card (C : Strategy W) (H : Hash)
    (law : ∀ w, observed C.prover C.calls H w = 1/(Fintype.card W : ℝ)) :
    Fintype.card W ≤ 1 + mixes C.tape := by
  apply work_card C H
  intro w
  rw [law]
  have : Nonempty W := ⟨w⟩
  exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

private theorem predecessor {n k : ℕ} (h : n ≤ 1+k) : n-1 ≤ k := by omega

theorem digest_mixes (C : Strategy Digest64) (H : Hash)
    (law : ∀ y, observed C.prover C.calls H y = 1/(Fintype.card Digest64 : ℝ)) :
    2^512-1 ≤ mixes C.tape :=
  predecessor (Qrom.digest_card.symm.trans_le (uniform_card C H law))

theorem digest_steps (C : Strategy Digest64) (H : Hash)
    (law : ∀ y, observed C.prover C.calls H y = 1/(Fintype.card Digest64 : ℝ)) :
    2^512-1 + C.calls ≤ C.tape.length := by
  have count := mixes_calls_le C.tape
  rw [Meter.Circuit.tape_calls] at count
  exact (Nat.add_le_add_right (digest_mixes C H law) _).trans count

theorem digest_length (C : Strategy Digest64) (H : Hash)
    (law : ∀ y, observed C.prover C.calls H y = 1/(Fintype.card Digest64 : ℝ)) :
    2^512-1 ≤ C.tape.length :=
  (digest_mixes C H law).trans (mixes_le _)

theorem digest_projected {q : ℕ} (M : Machine I Digest64 q) (i : I) (H : Hash)
    (law : ∀ y, M.law i H (fun z => if z = y then 1 else 0) =
      1/(Fintype.card Digest64 : ℝ)) :
    2^512-1 ≤ mixes (M.circuit i).tape := by
  apply predecessor
  refine Qrom.digest_card.symm.trans_le (machine_card M i H ?_)
  intro y
  rw [law]
  exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem prepared_tight {C : Strategy W} (ok : Draw.Prepared C) :
    mixes C.tape = C.tape.length := by
  refine Nat.le_antisymm (mixes_le _) ?_
  have full := uniform_card C blake (ok.law blake)
  rw [← ok.count] at full
  omega

theorem uniform_tape : uniform.tape.length = 2^512-1 :=
  (Nat.sub_eq_of_eq_add (Qrom.digest_card.symm.trans uniform_length.symm)).symm

theorem uniform_tight : mixes uniform.tape = 2^512-1 :=
  (prepared_tight uniform_prepared).trans uniform_tape

theorem uniform_minimal (C : Strategy Digest64) (H : Hash)
    (law : ∀ y, observed C.prover C.calls H y = 1/(Fintype.card Digest64 : ℝ)) :
    uniform.tape.length ≤ C.tape.length :=
  uniform_tape.trans_le (digest_length C H law)

end Cryptix.CertiAkita.Direct.Control.Support

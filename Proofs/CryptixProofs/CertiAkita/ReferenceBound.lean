import CryptixProofs.CertiAkita.BranchReduction
import CryptixProofs.CertiAkita.ReferenceSetup

/-!
# A nontrivial finite example of the successor reduction

The terminal map is injective on admissible scaled blocks for this
particular setup. This eliminates the ambiguity event without imposing
an assumption on arbitrary setup matrices. The event still requires
a weak opening of the terminal response.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

open scoped Classical
set_option exponentiation.threshold 512

theorem geometry :
    params.Covers ∧ params.tail = 8 ∧ fits params = true ∧ budget params = 24 ∧
      modulus^(params.tail+7) ≤ 2^256 := by
  decide +kernel

/-- A reversible update of both halves of the 512-bit answer. -/
def flip (u v : Word) : Word :=
  ((BitVec.ofFin u.1 ^^^ BitVec.ofFin v.1).toFin,
    (BitVec.ofFin u.2 ^^^ BitVec.ofFin v.2).toFin)

theorem self_inverse (u : Word) : Function.Involutive (flip u) := by
  intro v
  have roundtrip (a : BitVec 256) : BitVec.ofFin a.toFin = a := rfl
  simp only [flip, roundtrip, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def op (u : Word) := (self_inverse u).toPerm

theorem blank (u : Word) : op u (0,0) = u := by
  change flip u (0,0) = u
  simp [flip]

def initialKey := ((plan params 1).start 0 ⟨0,0,[0]⟩ 0 0).key

/-- Nonvacuous for up to six adversary queries, with one final
unitary and all 24 verifier queries charged. -/
theorem short_budget (Q : ℕ) (hQ : Q ≤ 6) :
    algebraicError params Q ≤ 998 / 1000 := by
  unfold algebraicError
  rw [geometry.2.2.2.1, geometry.2.1]
  have h : ((Q + 1 + 24 : ℕ) : ℝ) ≤ 31 := by exact_mod_cast (by omega : Q+1+24 ≤ 31)
  dsimp only
  calc
    _ ≤ 8 * (31:ℝ)^2 * (((8:ℕ) + 9 : ℝ) / modulus + 2 * 31 / 2^256) +
        2 * (24:ℕ) / 2^512 := by gcongr
    _ ≤ _ := by norm_num [modulus]

/-- A terminal opening exists at the actual point, but some digit,
row identity or carried evaluation fails for that same table. -/
def inconsistent (f : Qrom.Frame modulus) (a : Opening modulus) (H : Key params 1 → Word) :=
  ∃ w, authentic params 1 f a H w ∧ ¬ Algebraic params f a.proof (CoinsAt params 1 H f a) w

variable {W : Type} (frame : W → Qrom.Frame modulus)

theorem inconsistent_marked (out : W) (H : Key params 1 → Word)
    (h : onAccept params 1 frame inconsistent out H) :
    markedTrace params 1 frame (prefixTest params 1 (chosen params)) out H := by
  obtain ⟨ok,a,enc,w,auth,wrong⟩ := h
  obtain ⟨cert,carry⟩ := of_authentic params 1 H _ a (verified params 1 frame out H a ok enc) auth
  apply mismatch_marked params 1 frame
  refine ⟨ok,a,enc,?_⟩
  unfold mismatch
  dsimp only
  rw [chosen_eq params _ cert (unique_images _)]
  exact ⟨cert,carry,wrong⟩

/-- Fixed parameters, actual accepted bytes and arbitrary measured
statements. This bounds the joint event, without conditioning on the
existence of the terminal opening. -/
theorem inconsistent_bound [Fintype W] (A : Qrom.Prover (Key params 1) Word W) (Q : ℕ) :
    Qrom.probability A op Q (onAccept params 1 frame inconsistent) ≤ algebraicError params Q :=
  linked_bound params 1 frame _ (prefixTest params 1 (chosen params))
    (prefix_rate params 1 prime _) (by positivity) (inconsistent_marked frame)
    A op blank initialKey Q

end Cryptix.CertiAkita.OracleReplay.Tagged.Example

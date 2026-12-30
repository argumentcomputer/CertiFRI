import CryptixProofs.CertiAkita.OracleReplayOrder
import CryptixProofs.CertiAkita.TaggedRate
import CryptixProofs.CertiAkita.RoundTrace
import CryptixProofs.CertiAkita.WireRecording

/-!
# Recorded-verifier and sum-check bounds for the finite tagged plan

These statements apply to the one-fold reference byte verifier. The
comparison at a query must be specified by the key alone, before its
answer. A commitment reduction justifying this choice for a malicious
prover remains separate.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle Sumcheck
open scoped Classical
set_option exponentiation.threshold 512

variable {q : ℕ} [NeZero q]

/-- The two incoming targets, messages and any equality weight must be
fixed when the oracle is sampled. Only accepted scalar draws count. -/
def mark (test : RoundPair q) (w : Word) :=
  fitsDraw q 1 w.2 = true ∧ test.hit (digit q w 0)

theorem mark_rate (hq : Nat.Prime q) (test : RoundPair q) :
    FractionLE (mark test) (3 / (q : ℝ)) := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  cases test with
  | range a b tau s t =>
    by_cases h : s = t
    · exact (FractionLE.false.mono_left
        (fun _ hp => hp.2.1 h)).mono_right (by positivity)
    · have small := (range_roots hq a b tau s t h).trans (by decide : 2 ≤ 3)
      have base := scalar_rate _ 3 small
      rw [Nat.cast_ofNat] at base
      exact base.mono_left fun _ hp => ⟨hp.1,hp.2.2⟩
  | fused a b s t =>
    by_cases h : s = t
    · exact (FractionLE.false.mono_left
        (fun _ hp => hp.2.1 h)).mono_right (by positivity)
    · have base := scalar_rate _ 3 (fused_roots hq a b s t h)
      rw [Nat.cast_ofNat] at base
      exact base.mono_left fun _ hp => ⟨hp.1,hp.2.2⟩

variable (p : Params q) (tries : ℕ) {W : Type} [Fintype W]
  (frame : W → Qrom.Frame q)
  (A : Qrom.Prover (Key p tries) Word W)
  (op : Word → Equiv.Perm Word) (hop : ∀ u, op u (0,0) = u) (x₀ : Key p tries)

include hop in
/-- All completions of the recorded database must accept the actual bytes.
The explicit second term accounts for every verifier query. -/
theorem recording (Q : ℕ) (bad : W → Prop) :
    Qrom.probability A op Q (fun w H =>
      bad w ∧ Qrom.accepts p (plan p tries) frame w H) ≤
      Qrom.recordedProbability p (plan p tries) frame A op x₀ (0,0) Q bad +
      2 * (budget p : ℝ) / 2^512 := by
  have h := Qrom.wire_recording p (plan p tries) frame A op x₀ (0,0) hop Q bad
  rwa [word_card, Nat.cast_pow, Nat.cast_ofNat] at h

include hop x₀ in
/-- A comparison hit on any recorded query of the accepted opening.
The rate includes rejection of the unused tail of a 256-bit scalar draw. -/
theorem round_bound (hq : Nat.Prime q) (Q : ℕ) (predict : Key p tries → RoundPair q) :
    Qrom.probability A op Q (Qrom.markedFrame p (plan p tries) frame
      (fun x => mark (predict x))) ≤
      16 * ((Q+1+budget p : ℕ) : ℝ)^2 * (3 / q) + 2 * (budget p : ℝ) / 2^512 := by
  have h := Qrom.wire_marked p (plan p tries) frame A op x₀ (0,0) hop Q
    (fun x => mark (predict x)) (fun x => mark_rate hq _) (by positivity)
  rwa [word_card, Nat.cast_pow, Nat.cast_ofNat] at h

end Cryptix.CertiAkita.OracleReplay.Tagged

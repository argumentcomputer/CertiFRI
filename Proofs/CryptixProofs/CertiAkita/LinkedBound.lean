import CryptixProofs.CertiAkita.HistoryTrace
import CryptixProofs.CertiAkita.LinkProgress
import CryptixProofs.CertiAkita.WireRecording

/-!
# Adaptive prefix tests on the tagged Akita byte verifier

A test can reconstruct its comparison from all messages and coins
preceding this key. The compressed-database bound covers both repeated
outgoing links and a fresh link completing a previously queried suffix.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle
open scoped Classical
set_option exponentiation.threshold 512

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) (P : W → (Key p tries → Word) → Prop)
  (test : List (Key p tries × Word) → Key p tries → Word → Prop)

/-- A single marked query in the verified trace, including the exact
prior prefix used for the test. -/
def markedTrace (w : W) (H : Key p tries → Word) : Prop :=
  Qrom.accepts p (plan p tries) frame w H ∧
    occurs test (trace H (Qrom.program p (plan p tries) frame (0,0) w))

theorem witnesses_link (seen : ∀ w H, P w H → markedTrace p tries frame test w H) :
    Qrom.witnesses (Qrom.program p (plan p tries) frame (0,0)) P (badLink p tries test) := by
  intro w H hp D recorded
  obtain ⟨ok,hit⟩ := seen w H hp
  let f := frame w
  have h := linked_accept p tries H f.commitment f.point f.value (0,0) f.bytes ok
  exact Or.inr (hit.record h recorded)

/-- N counts the actual verifier budget, Q adversary queries and one
extra call for its last unitary. This is a bound for the marked event
only. Unmarked acceptance is not charged to this estimate. -/
theorem linked_bound [Fintype W] {ε : ℝ}
    (rate : ∀ pre x, FractionLE (test pre x) ε) (hε : 0 ≤ ε)
    (seen : ∀ w H, P w H → markedTrace p tries frame test w H)
    (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word)
    (hop : ∀ u, op u (0,0) = u) (x₀ : Key p tries) (Q : ℕ) :
    let N : ℝ := (Q+1+budget p : ℕ)
    Qrom.probability A op Q P ≤ 8 * N^2 * (ε + 2*N / 2^256) + 2 * (budget p : ℝ) / 2^512 := by
  have h := Qrom.database_bound (Qrom.program p (plan p tries) frame (0,0)) P
    A op x₀ (0,0) hop Q (budget p) (fun _ => queryBound_verify p (plan p tries) _ _ _ _ _)
    (witnesses_link p tries frame P test seen)
    (link_progress p tries test rate hε (Q+1+budget p))
  rwa [word_card, Nat.cast_pow, Nat.cast_ofNat] at h

end Cryptix.CertiAkita.OracleReplay.Tagged

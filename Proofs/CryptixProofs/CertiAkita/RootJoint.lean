import CryptixProofs.CertiAkita.RootBounds

/-!
# Joint QROM experiment for the public root certificate

The measured output can choose the entire frame, including nonce,
commitment, claimed evaluation and response vectors. One domain is
the original tagged reference oracle. The second is independently
indexed by the complete root request and slot. The probabilities are
joint events over both domains and the final measurement.
-/

noncomputable section

namespace Cryptix.CertiAkita.RootBatch

open OracleReplay
open scoped Classical

variable {q : ℕ} [NeZero q] (p : Params q) (tries cap k : ℕ)
  {W : Type} (frame : W → Qrom.Frame q)

def missing (w : W) (H : Tagged.Key p tries → Tagged.Word) (G : Draw p tries k) :=
  let o := (Tagged.plan p tries).oracle H
  admitted p cap o k (frame w) G ∧ ¬hasSource p cap o k (frame w)

/-- The success predicate includes the verifier's original prefix,
both recomputed payloads, the weak opening and the decoded evaluation. -/
def failedExtraction (w : W) (H : Tagged.Key p tries → Tagged.Word) (G : Draw p tries k) :=
  let o := (Tagged.plan p tries).oracle H
  admitted p cap o k (frame w) G ∧ ¬recovered p cap o k (frame w) G

variable [Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word)
  (hop : ∀ u, op u (0,0) = u) (inv : ∀ u, Function.Involutive (op u)) (Q : ℕ)

include hop inv

/-- Existence of a weak source for the exact paths authenticated by the
verifier. This statement does not assert identity with an earlier input. -/
theorem existence_128 (width : p.count ≤ 256) (hh : half q + half q = 1) (hk : 264 ≤ k) :
    A.probability₂ op Q (missing p tries cap k frame) ≤
      (((Q+1 : ℕ) : ℝ) / 2^128)^2 / 2 := by
  apply A.right_bound
  intro H
  exact missing_fixed p ((Tagged.plan p tries).oracle H) cap k
    (fun s : Tagged.Key p tries × Tagged.Word × W => frame s.2.2)
    (A.right op Q H) op hop inv Q width hh hk

/-- Public recovery including actual coefficient and payload checks.
The stronger sample requirement controls the executable pair search. -/
theorem extraction_128 (width : p.count ≤ 256) (hk : recoverySlots p ≤ k) :
    A.probability₂ op Q (failedExtraction p tries cap k frame) ≤
      (((Q+1 : ℕ) : ℝ) / 2^128)^2 / 2 := by
  apply A.right_bound
  intro H
  exact failure_fixed p ((Tagged.plan p tries).oracle H) cap k
    (fun s : Tagged.Key p tries × Tagged.Word × W => frame s.2.2)
    (A.right op Q H) op hop inv Q width hk

theorem extraction_at_64 (width : p.count ≤ 256) (hk : recoverySlots p ≤ k)
    (hQ : Q+1 ≤ 2^64) :
    A.probability₂ op Q (failedExtraction p tries cap k frame) ≤ 1 / 2^129 := by
  have h : ((Q+1 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  refine (extraction_128 p tries cap k frame A op hop inv Q width hk).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 2 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.RootBatch

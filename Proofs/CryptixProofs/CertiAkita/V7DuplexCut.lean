import CryptixProofs.CertiAkita.V7DuplexStream

/-!
# Reversible partition of one consecutively read v7 word stream

Split the stream into a fixed-size rejection window and the remaining
input for later draws. Preserve each word that the reader actually
uses. After termination, fill the unused part of the window from the
far end of the stream. The next input thus starts at the exact physical
cursor. The partition is a bijection even for adaptive readers.
-/

namespace Cryptix.CertiAkita.V7Duplex.Pack

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.HonestRunOracle
open Cryptix.CertiWHIR.Hop3Air
open V7Sample

variable {α : Type} {m n : ℕ}

/-- When no further words are requested, allocate the last n words
as padding and keep the initial m words for subsequent reads. -/
def unused (m n : ℕ) : Tape (m+n) ≃ Tape n × Tape m :=
  (Equiv.arrowCongr (finSumFinEquiv (m := m) (n := n)).symm (Equiv.refl UInt64)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))

theorem unused_tail (m n : ℕ) (c : V7Challenger) :
    (unused m n (stream (m+n) c)).2 = stream m c := rfl

/-- The current head controls only the permutation of the remaining
input. `Within` rules out observations and premature end of tape. -/
def cut (m : ℕ) : (n : ℕ) → Rd α → Tape (m+n) ≃ Tape n × Tape m
  | 0, _ => unused m 0
  | n+1, .read k =>
    (Fin.consEquiv (fun _ : Fin (m+n+1) => UInt64)).symm.trans
      ((Equiv.prodShear (Equiv.refl UInt64) (fun w => cut m n (k w))).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (Fin.consEquiv (fun _ => UInt64)) (Equiv.refl _))))
  | n+1, _ => unused m (n+1)

theorem cut_done (m n : ℕ) (a : α) : cut m n (.done a) = unused m n := by
  cases n <;> rfl

theorem cut_read (m n : ℕ) (k : UInt64 → Rd α) (c : V7Challenger) :
    cut m (n+1) (.read k) (stream (m+(n+1)) c) =
      let r := cut m n (k c.sampleU64.2) (stream (m+n) c.sampleU64.1)
      (Fin.cons c.sampleU64.2 r.1, r.2) := rfl

/-- The allocated window and the residual stream reproduce the actual
reader outcome and the stream at its actual final state. -/
theorem cut_replay (m : ℕ) {r : Rd (Option α)} (bound : Within n r)
    {c c' : V7Challenger} {a : Option α} (run : drive r c = some (c',a)) :
    let p := cut m n r (stream (m+n) c)
    sample r p.1 = a ∧ p.2 = stream m c' := by
  induction bound generalizing c with
  | done v =>
    rw [drive] at run
    cases run
    rw [cut_done]
    refine ⟨?_,unused_tail ..⟩
    unfold sample
    cases List.ofFn _ <;> rfl
  | read k ih =>
    rw [cut_read]
    dsimp only
    rw [sample,List.ofFn_cons,feed]
    exact ih c.sampleU64.2 (c := c.sampleU64.1) run

theorem cut_ext (m : ℕ) (c : V7Challenger) :
    let p := cut m 320 (extension 64) (stream (m+320) c)
    ext 64 p.1 = (V7Challenger.sampleExt5Aux 64 c).2 ∧
      p.2 = stream m (V7Challenger.sampleExt5Aux 64 c).1 :=
  cut_replay m (extension_bound 64) (drive_extension 64 c)

end Cryptix.CertiAkita.V7Duplex.Pack

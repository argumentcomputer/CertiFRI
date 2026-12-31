import CryptixProofs.CertiAkita.ShellPathBytes

/-!
# Client of the byte-level public path verifier

Both the verifier and the failure experiment use all levels and the
same authorized statement. The probability bound is for unequal
input tables with accepted folds. A valid public path is part of the
completeness premise. No secret openings are supplied or certified.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellPath

open ShellMessage (Message bounded)
open OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace)
open scoped Classical

attribute [local instance] ShellMessageMatrix.Bytes.labelsDecidable

variable (p : Plan) (cap : ℕ) (expected : Public.Statement)
  (tables : ShellMessageMatrix.Family p (bounded p cap))
  (step : Message p cap → ShellRepack.Step)

def Security :=
  (∀ b, (verifier p cap expected tables step b).run (ShellMessage.concrete p (bounded p cap)) =
    verify p cap expected tables step b) ∧
  (∀ b H, (trace H (verifier p cap expected tables step b)).length =
    calls p cap expected tables b) ∧
  (∀ k, (∀ m, (tables m).count ≤ k) → ∀ b,
    calls p cap expected tables b ≤ (p.depth + 1) * (k + 1)) ∧
  ∀ (W : Type) [Fintype W] (frame : W → ByteArray)
    (A : Qrom.Prover (ShellLink.Scalar p (Message p cap)) Digest64 W) (Q Nv : ℕ),
    (∀ w, calls p cap expected tables (frame w) ≤ Nv) →
    Q+Nv+1 ≤ 2^64 →
    Qrom.probability A Qrom.xor Q (violation p cap expected tables step frame) ≤
      17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 ∧
    17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 ≤ 1/2^131

theorem security : Security p cap expected tables step := by
  refine ⟨verifier_eq p cap expected tables step,exact_calls p cap expected tables step,?_,?_⟩
  · intro k h b
    exact (limit p cap expected tables b h).trans_eq (exact_depth p k).1
  · intro W _ frame A Q Nv budget range
    exact ⟨sound p cap expected tables step frame A Q Nv budget range,curve Q Nv range⟩

theorem sound_ep1 (bs : ByteArray) (yes : verify p cap expected tables step bs = true) :
    bs.size ≤ ShellFrames.bound p cap ∧
    (∀ more, more ≠ ByteArray.empty → verify p cap expected tables step (bs ++ more) = false) ∧
    (∃ m ms, (m :: ms).map Prod.fst = List.finRange p.levels.length ∧
      (∀ z ∈ m :: ms, z.2.1 = expected) ∧ ShellFrames.encode p cap (m :: ms) = bs ∧
      Valid p (bounded p cap) tables (repack p cap tables step)
        (ShellMessage.concrete p (bounded p cap)) m ms) ∧
    Security p cap expected tables step :=
  ⟨short p cap expected tables _ yes,unique p cap expected tables _ yes,
    valid_links p cap expected tables step bs yes,security ..⟩

/-- One or two nonterminal folds, two blocks per level and one
terminal comparison require at most nine verifier queries. -/
theorem two_blocks {W : Type} [Fintype W] (frame : W → ByteArray)
    (A : Qrom.Prover (ShellLink.Scalar p (Message p cap)) Digest64 W) (Q : ℕ)
    (width : ∀ m, (tables m).count ≤ 2) (range : Q + 10 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (violation p cap expected tables step frame) ≤ 1/2^131 := by
  have budget (w : W) : calls p cap expected tables (frame w) ≤ 9 :=
    (limit p cap expected tables (frame w) width).trans (exact_depth p 2).2
  exact (sound p cap expected tables step frame A Q 9 budget range).trans (curve Q 9 range)

end Cryptix.CertiAkita.Shallow.ShellPath

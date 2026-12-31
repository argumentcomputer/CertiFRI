import CryptixProofs.CertiAkita.ShellMessageRowIssue
import CryptixProofs.CertiAkita.ShellLinkBound

/-!
# An adaptively selected comparison in the joint scalar experiment

The table family and message codec are fixed before the experiment.
The measured packet may select the entire message. The budget covers
one parent and its finite child window. The probability is for the
uniform joint oracle. The concrete hash instantiation is an execution
identity in the replay module.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageRow

open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

theorem bound {M W : Type} [Fintype M] [DecidableEq M] [Fintype W]
    (p : Plan) (codec : ShellMessage.Codec p M) (rows : Rows p codec)
    (choose : W → M) (A : Qrom.Prover (ShellLink.Scalar p M) Digest64 W) (Q Nv : ℕ)
    (room : ∀ w, (rows (choose w)).n + 1 ≤ Nv) (range : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (event p codec rows choose) ≤
      17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 :=
  ShellLink.covered p codec.level (test p codec rows) (replay p codec rows choose)
    A Q Nv (event p codec rows choose)
    (fun w H => (issue_iff p codec rows H choose w).mpr)
    (test_rate p codec rows) (budget p codec rows choose room) range

end Cryptix.CertiAkita.Shallow.ShellMessageRow

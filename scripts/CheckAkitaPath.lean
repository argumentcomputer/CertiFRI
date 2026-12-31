import CryptixProofs.CertiAkita

/-!
# Downstream byte and oracle budget for a public folded equality

The statement and both resolved input tables are public. The size
calculation bounds the chosen internal frame format. It makes no
assumption about which PCS openings would fit into those prefixes.
-/

noncomputable section
namespace CertiAkitaPathCheck

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open OuterAir.Paired
open ShellMessage (Message bounded)
open Cryptix.CertiBlake2b (Digest64)

attribute [local instance] ShellMessageMatrix.Bytes.labelsDecidable

def cap : Plan → ℕ
  | .one _ _ => 49613
  | .two _ _ _ => 32947

theorem size (p : Plan) : ShellFrames.bound p (cap p) < 100000 := by
  cases p with
  | one a b => exact (by decide : 2 * (ShellFrames.width 49613 + 384 + 49613) < 100000)
  | two a b c => exact (by decide : 3 * (ShellFrames.width 32947 + 384 + 32947) < 100000)

variable (p : Plan) (expected : Public.Statement)
  (tables : ShellMessageMatrix.Family p (bounded p (cap p)))
  (step : Message p (cap p) → ShellRepack.Step)

theorem client (bs : ByteArray) (yes : ShellPath.verify p (cap p) expected tables step bs = true) :
    bs.size < 100000 ∧
    (∀ more, more ≠ ByteArray.empty →
      ShellPath.verify p (cap p) expected tables step (bs ++ more) = false) ∧
    ShellPath.Security p (cap p) expected tables step := by
  obtain ⟨short,trailing,_,game⟩ := ShellPath.sound_ep1 p (cap p) expected tables step bs yes
  exact ⟨short.trans_lt (size p),trailing,game⟩

theorem two_blocks {W : Type} [Fintype W] (frame : W → ByteArray)
    (A : Qrom.Prover (ShellLink.Scalar p (Message p (cap p))) Digest64 W) (Q : ℕ)
    (width : ∀ m, (tables m).count ≤ 2) (range : Q+10 ≤ 2^64) :
    (∀ bs, (ShellPath.verifier p (cap p) expected tables step bs).QueryBound 9) ∧
    Qrom.probability A Qrom.xor Q (ShellPath.violation p (cap p) expected tables step frame) ≤
      (1:ℝ)/2^131 := by
  refine ⟨fun bs => ?_,ShellPath.two_blocks p (cap p) expected tables step frame A Q width range⟩
  exact (ShellPath.cost p (cap p) expected tables step bs).mono
    ((ShellPath.limit p (cap p) expected tables bs width).trans (ShellPath.exact_depth p 2).2)

#print axioms ShellPath.sound_ep1
#print axioms ShellPath.built
#print axioms ShellPath.exact_calls
#print axioms ShellPath.sound
#print axioms client
#print axioms two_blocks

end CertiAkitaPathCheck

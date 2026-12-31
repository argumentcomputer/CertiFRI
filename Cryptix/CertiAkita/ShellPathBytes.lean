import Cryptix.CertiAkita.ShellPathFrames
import Cryptix.CertiAkita.ShellRepack

/-!
# Framed, balanced transfers between public shell comparisons

Each successor is the checked repacking of both actual folded
outputs. The final level consumes its own fresh digests. The claims
are equalities between publicly resolved tables. There is no hidden
opening or extraction premise in this verifier.
-/

namespace Cryptix.CertiAkita.Shallow.ShellPath

open ShellMessage (Message bounded)
open OuterAir.Paired

variable (p : Plan) (cap : Nat) (expected : Public.Statement)
  (tables : ShellMessageMatrix.Family p (bounded p cap))
  (step : Message p cap → ShellRepack.Step)

def repack : Edge p (bounded p cap) tables :=
  fun m ds z => ShellRepack.link (step m) (tables m) ds (tables z)

theorem reflects : Reflects p (bounded p cap) tables (repack p cap tables step) := by
  intro m ds z link same
  rw [ShellMessageMatrix.Bytes.equal,beq_iff_eq]
  exact ShellRepack.reflects link same

theorem preserves : Preserves p (bounded p cap) tables (repack p cap tables step) := by
  intro m ds z link same
  rw [ShellMessageMatrix.Bytes.equal,beq_iff_eq] at same
  exact ShellRepack.preserves link same

def verify (bs : ByteArray) :=
  check p cap expected tables (repack p cap tables step) bs

theorem built (m : Message p cap) (ms : List (Message p cap))
    (order : (m :: ms).map Prod.fst = List.finRange p.levels.length)
    (scopes : ∀ z ∈ m :: ms, z.2.1 = expected)
    (links : Valid p (bounded p cap) tables (repack p cap tables step)
      (ShellMessage.concrete p (bounded p cap)) m ms)
    (same : (tables m).lhs = (tables m).rhs) :
    verify p cap expected tables step (ShellFrames.encode p cap (m :: ms)) = true :=
  honest p cap expected tables _ (preserves p cap tables step) m ms order scopes links same

end Cryptix.CertiAkita.Shallow.ShellPath

import Cryptix.CertiAkita.ShellMessageRow
import Cryptix.CertiAkita.ShellMessage

/-!
# Comparing rows from a bounded parent preimage

Decode the expected level and lane zero. On success the link hashes the
exact bytes supplied by the caller, including the public statement and
the entire remaining prefix. A malformed message returns false.
-/

namespace Cryptix.CertiAkita.Shallow.ShellMessageRow

open Cryptix.CertiBlake2b (hashWithPersonal)
open ShellMessage (Level Message bounded parentInput)

variable (p : Plan) (cap : Nat) (rows : Rows p (bounded p cap))
    (level : Level p) (b : ByteArray)

def bytes : Bool :=
  (ShellMessage.read? p cap level 0 b).any (native p (bounded p cap) rows)

attribute [local irreducible] ShellMessage.read? ShellRow.collision native

theorem bytes_iff :
    bytes p cap rows level b = true ↔
      ∃ m : Message p cap, m.1 = level ∧ parentInput p (bounded p cap) m 0 = b ∧
        ShellRow.collision p m.1 (hashWithPersonal ShellMessage.personal b)
          (rows m).fits (rows m).x (rows m).y = true := by
  rw [bytes,Option.any_eq_true]
  constructor
  · rintro ⟨m,read,ok⟩
    obtain ⟨selected,exactBytes⟩ := (ShellMessage.read_iff ..).mp read
    rw [native_eq,ShellMessage.link_eq,exactBytes] at ok
    exact ⟨m,selected,exactBytes,ok⟩
  · rintro ⟨m,selected,exactBytes,ok⟩
    refine ⟨m,(ShellMessage.read_iff ..).mpr ⟨selected,exactBytes⟩,?_⟩
    rw [native_eq,ShellMessage.link_eq,exactBytes]
    exact ok

theorem bytes_parent (m : Message p cap) :
    bytes p cap rows m.1 (parentInput p (bounded p cap) m 0) =
      native p (bounded p cap) rows m := by
  rw [bytes,ShellMessage.read_parent]
  rfl

end Cryptix.CertiAkita.Shallow.ShellMessageRow

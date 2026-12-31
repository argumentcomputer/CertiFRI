import Cryptix.CertiAkita.ShellMessageMatrix
import Cryptix.CertiAkita.ShellMessage

/-!
# Authorized byte input to a folded matrix equality test

The input is a canonical parent preimage at lane zero, including the
full public scope. A fixed resolver constructs the two tables from the
message. The test compares all folded output cells. The language for
the soundness theorem instead requires equality of the input tables.
-/

namespace Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes

open Fp128 Fp128.UnitShell
open OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)

variable (p : Plan) (cap : Nat) (level : ShellMessage.Level p) (expected : Public.Statement)

abbrev Label := ShellMessage.Message p cap

def authorized? (bs : ByteArray) : Option (Label p cap) := do
  let m ← ShellMessage.read? p cap level 0 bs
  if Public.scopeBytes m.2.1 != Public.scopeBytes expected then return ← none
  return m

theorem authorized_iff (bs : ByteArray) (m : Label p cap) :
    authorized? p cap level expected bs = some m ↔
      m.1 = level ∧ m.2.1 = expected ∧
        ShellMessage.parentInput p (ShellMessage.bounded p cap) m 0 = bs := by
  rw [authorized?]
  constructor
  · intro hit
    obtain ⟨z,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    simp only [bne_iff_ne,ne_eq] at rest
    split at rest
    · cases rest
    next eq =>
      cases rest
      obtain ⟨l,b⟩ := (ShellMessage.read_iff ..).mp read
      exact ⟨l,Public.scope_injective (Decidable.not_not.mp eq),b⟩
  · rintro ⟨l,st,b⟩
    rw [(ShellMessage.read_iff ..).mpr ⟨l,b⟩]
    simp [st]

variable (tables : Family p (ShellMessage.bounded p cap))

def language (bs : ByteArray) :=
  ∃ m : Label p cap, m.1 = level ∧ m.2.1 = expected ∧
    ShellMessage.parentInput p (ShellMessage.bounded p cap) m 0 = bs ∧
    (tables m).lhs = (tables m).rhs

def equal {u : Profile} (b : Batch u) (ds : Recover.Digests b.count) :=
  Recover.fold u b.stride ds b.lhs == Recover.fold u b.stride ds b.rhs

def folded (m : Label p cap) (H : ShellMessage.Scalar p (Label p cap) → Digest64) :=
  let d := H (.inl m,0)
  equal (tables m) (Vector.ofFn fun j =>
    H (address p (ShellMessage.bounded p cap) tables m d j))

def verifyWith (bs : ByteArray) (H : ShellMessage.Scalar p (Label p cap) → Digest64) :=
  (authorized? p cap level expected bs).any fun m => folded p cap tables m H

def verify (bs : ByteArray) :=
  verifyWith p cap level expected tables bs (ShellMessage.concrete p (ShellMessage.bounded p cap))

theorem complete {bs : ByteArray} (good : language p cap level expected tables bs)
    (H : ShellMessage.Scalar p (Label p cap) → Digest64) :
    verifyWith p cap level expected tables bs H = true := by
  obtain ⟨m,hl,hs,hb,same⟩ := good
  rw [verifyWith,(authorized_iff ..).mpr ⟨hl,hs,hb⟩,Option.any_some,folded,equal,same,beq_self_eq_true]

end Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes

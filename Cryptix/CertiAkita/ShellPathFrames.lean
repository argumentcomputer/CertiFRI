import Cryptix.CertiAkita.ShellFrames
import Cryptix.CertiAkita.ShellPath

/-!
# Public path input and original-table claim

The target fixes the plan, statement, prefix bound and table resolver.
A path always uses every level. Missing and empty inputs are rejected.
The claimed equality is at the original level before any challenges.
-/

namespace Cryptix.CertiAkita.Shallow.ShellPath

open ShellMessage (Message bounded)
open OuterAir.Paired

variable (p : Plan) (cap : Nat) (expected : Public.Statement)
  (tables : ShellMessageMatrix.Family p (bounded p cap))
  (edge : Edge p (bounded p cap) tables)

def claim (bs : ByteArray) :=
  ∃ m ms, ShellFrames.read? p cap expected bs = some (m :: ms) ∧
    (tables m).lhs = (tables m).rhs

def check (bs : ByteArray) :=
  (ShellFrames.read? p cap expected bs).any (native p (bounded p cap) tables edge)

theorem check_iff (bs : ByteArray) :
    check p cap expected tables edge bs = true ↔
    ∃ m ms, ShellFrames.read? p cap expected bs = some (m :: ms) ∧
      loop p (bounded p cap) tables edge (ShellMessage.concrete p (bounded p cap)) m ms = true := by
  rw [check,Option.any_eq_true]
  constructor
  · rintro ⟨_|⟨m,ms⟩,read,ok⟩
    · cases ok
    · exact ⟨m,ms,read,ok⟩
  · rintro ⟨m,ms,read,ok⟩
    exact ⟨m :: ms,read,ok⟩

theorem short {bs : ByteArray} (yes : check p cap expected tables edge bs = true) :
    bs.size ≤ ShellFrames.bound p cap := by
  obtain ⟨m,ms,read,_⟩ := (check_iff ..).mp yes
  exact Nat.le_of_not_lt fun large => by rw [ShellFrames.oversized p cap expected large] at read;cases read

theorem unique {bs : ByteArray} (yes : check p cap expected tables edge bs = true)
    (more : ByteArray) (ne : more ≠ ByteArray.empty) :
    check p cap expected tables edge (bs ++ more) = false := by
  obtain ⟨m,ms,read,_⟩ := (check_iff ..).mp yes
  rw [check,ShellFrames.no_trailing p cap expected read more ne]
  rfl

theorem honest (preserve : Preserves p (bounded p cap) tables edge)
    (m : Message p cap) (ms : List (Message p cap))
    (order : (m :: ms).map Prod.fst = List.finRange p.levels.length)
    (scopes : ∀ z ∈ m :: ms, z.2.1 = expected)
    (links : Valid p (bounded p cap) tables edge (ShellMessage.concrete p (bounded p cap)) m ms)
    (same : (tables m).lhs = (tables m).rhs) :
    check p cap expected tables edge (ShellFrames.encode p cap (m :: ms)) = true :=
  (check_iff ..).mpr ⟨m,ms,ShellFrames.read_encode p cap expected _ order scopes,
    complete p _ tables edge _ preserve m ms links same⟩

end Cryptix.CertiAkita.Shallow.ShellPath

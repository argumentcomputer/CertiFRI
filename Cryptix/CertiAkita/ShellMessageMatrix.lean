import Cryptix.CertiAkita.ShellMessageKey
import Cryptix.CertiAkita.ShellRecover

/-!
# Comparing entire packed tables at an authenticated shell address

A message fixes a pair of block tables. Inputs may have any number
of columns and any positive embedding stride. Every output column
shares the same digest vector. The event is equality of all outputs
on unequal inputs. Protocol acceptance is a separate predicate.
-/

namespace Cryptix.CertiAkita.Shallow.ShellMessageMatrix

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

structure Batch (u : Profile) where
  count : Nat
  stride : Nat
  width : Nat
  fits : count ≤ 2^64
  positive : 0 < stride
  lhs : Vector (Recover.Columns u stride width) count
  rhs : Vector (Recover.Columns u stride width) count

variable {u : Profile}

def Batch.compare (b : Batch u) (ds : Recover.Digests b.count) :=
  b.lhs != b.rhs &&
    Recover.fold u b.stride ds b.lhs == Recover.fold u b.stride ds b.rhs

theorem Batch.compare_iff (b : Batch u) (ds : Recover.Digests b.count) :
    b.compare ds = true ↔ b.lhs ≠ b.rhs ∧
    Recover.fold u b.stride ds b.lhs = Recover.fold u b.stride ds b.rhs := by
  rw [compare,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]

theorem Batch.live (b : Batch u) (ds : Recover.Digests b.count) (yes : b.compare ds = true) :
    0 < b.count := by
  by_cases no : 0 < b.count
  · exact no
  · exfalso
    apply ((b.compare_iff ds).mp yes).1
    exact Vector.ext fun _ h => False.elim (no (Nat.zero_lt_of_lt h))

variable {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)

abbrev Family := ∀ m, Batch (p.levels.get (codec.level m))

variable (tables : Family p codec)

def address (m : M) (d : Digest64) (j : Fin (tables m).count) : ShellMessage.Scalar p M :=
  (.inr (codec.level m,d),Fin.castLE (tables m).fits j)

def evaluate (m : M) (H : ShellMessage.Scalar p M → Digest64) : Bool :=
  let d := H (.inl m,0)
  (tables m).compare (Vector.ofFn fun j => H (address p codec tables m d j))

def native (m : M) := evaluate p codec tables m (ShellMessage.concrete p codec)

end Cryptix.CertiAkita.Shallow.ShellMessageMatrix

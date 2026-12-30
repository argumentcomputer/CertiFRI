import Cryptix.CertiAkita.ColumnBatch
import Cryptix.CertiAkita.ColumnWords
import Cryptix.CertiAkita.Fp128

/-!
# Experimental three-point check for the 20-column layout

The first three little-endian 128-bit slots of one digest each supply
one scalar. Reject noncanonical words, without resampling. Use successive
squares as the six column coordinates. One invocation needs three
evaluations of the same committed table. The caller chooses how to
authenticate those evaluations. This is independent of the Rust codecs.
-/

namespace Cryptix.CertiAkita.ColumnBatch

open Cryptix.CertiBlake2b Fp128

/-- The first coordinate binds the low column bit. -/
def powers {q : Nat} [NeZero q] : Nat → Fin q → List (Fin q)
  | 0, _ => []
  | n+1, r => r :: powers n (r*r)

/-- A check is meaningful only against the commitment identified by
the prefix used for this digest. The last 44 targets are fixed to zero. -/
def checkWord (z : List F) (v : Vector F 20)
    (verify : List F → F → Bool) (u : Qrom.Word) : Bool :=
  if h : u.val < q then
    let s := powers 6 (⟨u.val, h⟩ : F)
    verify (z ++ s) (expected s (padded v))
  else false

/-- No fallback to a single point, including after a failed scalar draw. -/
def checkThree (z : List F) (v : Vector F 20)
    (verify : List F → F → Bool) (d : Digest64) : Bool :=
  let u := Qrom.unpack d
  checkWord z v verify u.1 && checkWord z v verify u.2.1 && checkWord z v verify u.2.2.1

end Cryptix.CertiAkita.ColumnBatch

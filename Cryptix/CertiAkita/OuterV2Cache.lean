import Cryptix.CertiAkita.OuterGkrProver

/-!
# Incremental child-table folding for the indexed GKR prover

Keep the two or four children of a parent adjacent. Binding one parent
coordinate pairs consecutive rows while preserving each child column.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cache

open Fp128 OuterLogUp

/-- Materialize the next half-size table in a single pass. -/
def shrink (fan : Fan) (table : Array Node) (r : Ext) : Array Node :=
  let width := 2^fan.bits
  Array.ofFn (n := table.size/2) fun k =>
    let left := width * (2 * (k.val / width)) + k.val % width
    foldPair r (lookup table left) (lookup table (left + width))

end Cryptix.CertiAkita.OuterGkr.V2.Cache

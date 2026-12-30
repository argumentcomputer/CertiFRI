import Cryptix.CertiAkita.FusedTree

/-! A depth-two sum of squares with the four Boolean leaves checked
through the same prefix tree. A changed message must invalidate the
tree even if chosen after observing the first coordinate. -/

namespace CryptixTest.CertiAkita.FusedTree

open Cryptix.CertiAkita Cryptix.CertiAkita.FusedTree

private def w (i : Nat) := Fin.ofNat 13 (i+1)
private def tree := honest 2 w w (fun _ => 0)

private def mutated : Tree 13 := fun pre =>
  let m := tree pre
  if pre == [1] then { m with constant := m.constant + 1 } else m

#guard allLeaves 2 w w 4 tree
#guard !allLeaves 2 w w 5 tree
#guard !allLeaves 2 w w 4 mutated
#guard path tree [0,0] == path mutated [0,0]
#guard path tree [1,0] != path mutated [1,0]
#guard mle (bits 13 4 8) w == 9

end CryptixTest.CertiAkita.FusedTree

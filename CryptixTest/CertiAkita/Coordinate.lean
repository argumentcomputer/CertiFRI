import Cryptix.CertiAkita.CoordinateGrid
import Lean

/-!
# Eight-neighbor recovery on a dense, nonperiodic table

The extraction test varies the subset ranks as well as the signs. The
input is an algebraic transcript. These are nine separate responses,
not observations obtained from a noninteractive prover.
-/

namespace CryptixTest.CertiAkita.Coordinate

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128
open Fp128.Coordinate QuadraticResponse

def dataGrid : OuterAir.Grid := Vector.ofFn fun i =>
  Fin.ofNat q ((i.val+1) * 0x90bcbc325af10207e7125ce4a5067161 + i.val^3)

def anchor : Challenges := Vector.ofFn fun i =>
  Sparse.candidate (0xb1172340514300071985ab00f43b6c01 + i.val*521)

def variant (i : Fin 8) : Challenges :=
  anchor.set i (Sparse.candidate (0x7ab68910cd564b3c77ab43051240f900 + i.val*719))

def check : IO Unit := do
  let x := anchor
  let a := QuadraticResponse.response dataGrid x
  let pairs : Neighbors := Vector.ofFn fun i =>
    let b := variant i
    (b,QuadraticResponse.response dataGrid b)
  for i in [:8] do
    if h : i < 8 then
      let j : Fin 8 := ⟨i,h⟩
      let delta := sub (x.get j) ((pairs.get j).1.get j)
      unless product (inverse delta) delta == unit do
        throw (IO.userError s!"challenge inverse at block {i}")
  let some g := opening? x a pairs | throw (IO.userError "honest recovery failed")
  unless g == dataGrid do throw (IO.userError "wrong grid")
  let duplicate := pairs.set 0 (x,a)
  unless (restore? x a duplicate).isNone do throw (IO.userError "repeated coordinate")
  let mixed := pairs.set 1 (pairs.get 0)
  unless (restore? x a mixed).isNone do throw (IO.userError "wrong coordinate")
  let bad := (original g).set 0 a
  unless !canonical bad do throw (IO.userError "uncanonical digits allowed")

run_cmd do
  check

end CryptixTest.CertiAkita.Coordinate

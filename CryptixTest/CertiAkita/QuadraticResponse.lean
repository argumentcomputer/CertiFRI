import Cryptix.CertiAkita.QuadraticResponseSmall
import Cryptix.CertiAkita.AirExample
import Lean

/-!
# Dense and sparse signed responses

Check exact signed endpoints, sparse tag canonicality, the fixed-size
boundary and the public-grid specialization of the root response.
-/

namespace CryptixTest.CertiAkita.QuadraticResponse

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.Fp128.QuadraticResponse

private def endpoints : Column := Vector.ofFn fun i =>
  match i.val % 8 with
  | 0 => -(Fin.ofNat q cap)
  | 1 => Fin.ofNat q cap
  | 2 => -1
  | 3 => 1
  | 7 => -512
  | _ => 0

private def oneColumn (x : Column) : Response :=
  Vector.ofFn fun i => if i.val = 0 then x else zero

private def roundtrip (z : Response) (count : Nat) : IO Unit := do
  let some dense := encode? z | throw (IO.userError "dense encoder")
  let some sparse := sparseEncode? z | throw (IO.userError "sparse encoder")
  unless dense.size == 63232 && sparse.size == 52+count*1216 &&
      active z == count && decode? dense == some z && sparseDecode? sparse == some z do
    throw (IO.userError "response round trip")

private def controls : IO Unit := do
  roundtrip (Vector.replicate 52 zero) 0
  roundtrip (oneColumn endpoints) 1
  roundtrip (Vector.replicate 52 endpoints) 52
  let pos := Fin.ofNat q (cap+1)
  for v in [pos,-pos] do
    let bad := oneColumn (zero.set 0 v)
    if check bad || (encode? bad).isSome || (sparseEncode? bad).isSome then
      throw (IO.userError "unchecked signed endpoint")
  let dense := encode (oneColumn endpoints)
  let sparse := sparseEncode (oneColumn endpoints)
  let allZero : ByteArray := ⟨Array.replicate 52 0⟩
  let explicitZero : ByteArray := ⟨#[1]⟩ ++ columnBytes zero ++ allZero.extract 1 52
  -- Field offset 417793 exceeds the inclusive cap by one. 524287
  -- exercises the final unused code of the 19-bit alphabet.
  for code in [417793,524287] do
    let lo := code + (417792 % 32)*524288
    let bad := le 3 lo ++ dense.extract 3 dense.size
    let badSparse := ⟨#[1]⟩ ++ le 3 lo ++ sparse.extract 4 sparse.size
    if (decode? bad).isSome || (sparseDecode? badSparse).isSome then
      throw (IO.userError "accepted out-of-range response")
  for bad in [dense.push 0,dense.extract 0 (dense.size-1)] do
    if (decode? bad).isSome then throw (IO.userError "wrong dense width")
  for bad in [explicitZero, allZero.set! 0 2, allZero.set! 51 1,
      allZero.extract 0 51, sparse.push 0, sparse.extract 0 1216,
      sparse.extract 0 (sparse.size-1), sparse.set! 0 0, sparse.set! 0 255,
      ByteArray.mk (Array.replicate 63285 0)] do
    if (sparseDecode? bad).isSome then throw (IO.userError "noncanonical sparse column")

private def honest (draw : ByteArray) : IO Unit := do
  let some c := challenges? draw | throw (IO.userError "expected eight challenge slots")
  let z := QuadraticResponse.response (grid Example.rows) c
  unless check z && active z ≤ 8 && (sparseEncode z).size ≤ 9780 &&
      sparseDecode? (sparseEncode z) == some z do
    throw (IO.userError "honest packing response")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  controls
  honest (← IO.FS.readBinFile (dir / "vectors" / "fp128_dense_14" / "root-draw.bin"))

end CryptixTest.CertiAkita.QuadraticResponse

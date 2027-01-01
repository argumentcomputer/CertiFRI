import Cryptix.CertiAkita.QuadProduct

/-!
Compare the four full quadratic ring fixtures with the CPU reference.
The directory must contain D.in and D.out for every supported D.
-/

set_option autoImplicit false

open Cryptix.CertiAkita

private def compareBytes (d : Nat) (got expected : ByteArray) : IO Unit := do
  unless got.size == expected.size do
    throw (IO.userError s!"D={d} produced {got.size} bytes, expected {expected.size}")
  unless got == expected do
    for i in [:expected.size] do
      if got[i]! != expected[i]! then
        throw (IO.userError s!"D={d} mismatch at byte {i}, got {got[i]!}, expected {expected[i]!}")
    throw (IO.userError s!"D={d} output comparison failed")

private def checkRow (dir : System.FilePath) (d : Nat) : IO Unit := do
  let input ← IO.FS.readBinFile (dir / s!"{d}.in")
  let expected ← IO.FS.readBinFile (dir / s!"{d}.out")
  unless input.size == d*32 && expected.size == d*64+32 do
    throw (IO.userError s!"D={d} wrong reference fixture length")
  let start ← IO.monoMsNow
  let some out := QuadProduct.fixture? d input |
    throw (IO.userError s!"D={d} rejected the canonical input or failed the scalar checks")
  compareBytes d out expected
  let elapsed := (← IO.monoMsNow) - start
  let p := Fp128.le 16 QuadField.p
  for bad in [input.extract 0 (input.size-1),input.push 0,
      p ++ input.extract 16 input.size,input.extract 0 (input.size-16) ++ p] do
    unless (QuadProduct.fixture? d bad).isNone do
      throw (IO.userError s!"D={d} accepted a malformed length or noncanonical coordinate")
  IO.println s!"D={d} input={input.size} matched={out.size} elapsed_ms={elapsed}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "CheckQuadRing DIRECTORY")
  unless (QuadProduct.fixture? 128 (ByteArray.mk (Array.replicate (128*32) 0))).isNone do
    throw (IO.userError "accepted unsupported ring dimension")
  for d in [256,512,1024,2048] do
    checkRow (System.FilePath.mk dir) d
  IO.println "All four quadratic ring fixtures matched the Rust output byte for byte."

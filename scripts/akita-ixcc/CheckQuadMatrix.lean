import Cryptix.CertiAkita.QuadSetup
import Cryptix.CertiAkita.QuadFold

/-!
Compare the actual p275 setup, each inner image, the B and D rows
and both compressed payloads with Rust. The diagnostic uses small
numbers of positions and blocks and the full ring dimensions.
-/

set_option autoImplicit false
open Cryptix.CertiAkita
open QuadField (F E p)

private def encode (xs : Array F) :=
  xs.foldl (fun b x => b ++ Fp128.le 16 x.val) ByteArray.empty

private def check (src expected : ByteArray) (setup : Array F) (m n : Nat) : IO Unit := do
  let count := 1024*m*n
  unless src.size == 16*count do throw (IO.userError "wrong matrix input length")
  let some xs := (List.range count).mapM (fun i => Fp128.readBounded? p src (16*i)) |
    throw (IO.userError "invalid source scalar")
  let xs := xs.toArray
  let len := 8192*max m n
  let s := setup.extract 0 len
  let images := QuadMatrixCommit.images s xs m n
  let raw := QuadMatrixCommit.outer s images n
  let cm := QuadCompress.compress setup raw
  let bytes := encode s ++ encode images ++ QuadProduct.encodeRow raw ++ QuadProduct.encodeRow cm
  unless bytes == expected do
    for i in [:min bytes.size expected.size] do
      if bytes[i]! != expected[i]! then throw (IO.userError s!"matrix mismatch at byte {i}")
    throw (IO.userError "matrix output length mismatch")
  unless (QuadRoot.parse? (QuadProduct.encodeRow cm)) == some cm &&
      (QuadMatrixCommit.commit? s xs m n) == some raw.toArray &&
      (QuadMatrixCommit.commit? s (xs.push 0) m n).isNone &&
      (QuadMatrixCommit.commit? (s.extract 0 (len-1)) xs m n).isNone do
    throw (IO.userError "matrix dimension or row parsing failure")
  IO.println s!"positions={m} blocks={n} matched={bytes.size}"

private def partials (src expected : ByteArray) (setup : Array F) (w : Nat) : IO Unit := do
  let k := w.log2
  let nv := 10 + 2*k
  let offset := 32*nv
  unless src.size == offset + 8*w*w*1024 do throw (IO.userError "wrong partial input length")
  let some point := (List.range nv).mapM (fun i => QuadField.read? src (32*i)) |
    throw (IO.userError "invalid quadratic point")
  let point := point.toArray
  let pack := QuadKernel.eqs (point.extract 0 2)
  let carrier := QuadKernel.eqs (point.extract 2 10)
  let pos := QuadKernel.eqs (point.extract 10 (10+k))
  let high := QuadKernel.eqs (point.extract (10+k) nv)
  let mut rows := #[]
  let mut scalar : E := 0
  for b in [:w] do
    let mut block := #[]
    for j in [:256] do
      let mut acc : E := 0
      for i in [:w] do
        for r in [:4] do
          let ix := (b*w+i)*1024+4*j+r
          let some x := LinkWire.unsigned? src (offset+ix*8) 8 |
            throw (IO.userError "missing cell")
          let z : Int := if x < 2^63 then x else (x : Int) - 2^64
          acc := acc + pack[r]!*pos[i]!*QuadWire.signed z
      block := block.push acc
      scalar := scalar + acc*carrier[j]!*high[b]!
    rows := rows ++ block.map (·.re) ++ block.map (·.im)
  let d := QuadMatrixCommit.row setup rows 256 (2*w) 0
  let bytes := encode rows ++ QuadProduct.encodeRow d ++ QuadField.encode scalar ++
    QuadProduct.encodeRow (QuadCompress.compress setup d)
  unless bytes == expected do throw (IO.userError s!"partial mismatch for width {w}")
  IO.println s!"partial width={w} matched={bytes.size}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "CheckQuadMatrix DIRECTORY")
  let read := fun name => IO.FS.readBinFile (System.FilePath.mk dir / name)
  let some s := QuadSetup.derive? 32768 | throw (IO.userError "setup rejected")
  for n in [0,1,4095,4096,4097,16384] do
    unless QuadSetup.derive? n == some (s.extract 0 n) do
      throw (IO.userError s!"wrong setup prefix {n}")
  unless (QuadSetup.derive? 16777217).isNone && (QuadCompress.compress?
      (s.extract 0 32767) (Vector.replicate 256 0)).isNone do
    throw (IO.userError "setup size guard")
  for (m,n) in [(1,1),(2,3),(4,2)] do
    let stem := s!"matrix-{m}-{n}"
    check (← read (stem ++ ".in")) (← read (stem ++ ".out")) s m n
    (← IO.getStdout).flush
  for w in [1,2,4] do
    partials (← read s!"partial-{w}.in") (← read s!"partial-{w}.out") s w
    (← IO.getStdout).flush
  IO.println "Matrix, partial opening and compression fixtures matched Rust."

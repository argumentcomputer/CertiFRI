import Cryptix.CertiAkita.ShellFrames
import Lean

/-!
# Complete public shallow batches

The Python SHA3-256 reference hashes three concatenated frames.
Each begins with struct.pack("<H8Q",len(body),1,2,256,512,1024,i,0,0).
Append the little-endian 64-bit words 1..8, the little-endian 128-bit
words j·(2^112+1) for j=1..16, then the body. Use the empty string,
bytes(range(256)) and bytes([2,17,0]) for levels 0, 1 and 2.
-/

namespace CryptixTest.CertiAkita.ShellFramesCases

open Cryptix.CertiAkita
open Cryptix.CertiAkita.Shallow
open Cryptix.CertiAkita.Shallow.ShellFrames

private def plan := Plan.two .d256 .d512 .d1024

private def st : OuterAir.Paired.Public.Statement :=
  ⟨⟨1,2,3,4,5,6,7,8⟩,Vector.ofFn fun i => Fin.ofNat Fp128.q ((i.val+1)*(2^112+1))⟩

private def reject (where_ : String) (bs : ByteArray) : IO Unit := do
  if (read? plan 256 st bs).isSome then
    throw (IO.userError s!"bad shell batch accepted at {where_}")

private def checkBatch : IO Unit := do
  let empty := ByteArray.empty
  let full := ByteArray.mk (Array.ofFn fun i : Fin 256 => UInt8.ofFin i)
  let last := ByteArray.mk #[2,17,0]
  let some a := ShellMessage.message? plan 256 ⟨0,by decide⟩ st empty
    | throw (IO.userError "empty prefix")
  let some b := ShellMessage.message? plan 256 ⟨1,by decide⟩ st full
    | throw (IO.userError "full prefix")
  let some c := ShellMessage.message? plan 256 ⟨2,by decide⟩ st last
    | throw (IO.userError "terminal prefix")
  let bs := encode plan 256 [a,b,c]
  let some ms := read? plan 256 st bs | throw (IO.userError "reference batch")
  unless bs.size == 1417 && Cryptix.Sha3.sha3_256 bs ==
      Fp128.le 32 0xcfe24a93c6284603a092b735f9bd070aaaebc85377f62f76505944c0d43bfd0e &&
      ms.map (·.1.val) == [0,1,2] && ms.map (·.2.2.bytes) == [empty,full,last] &&
      encode plan 256 ms == bs do
    throw (IO.userError "reference batch round trip or Python digest")
  for bad in [[a,b],[a,c,b],[a,a,c],[a,b,b],[a,b,c,c],[b,c,a],[]] do
    reject "plan order or count" (encode plan 256 bad)
  let first := frame plan 256 a
  let middle := frame plan 256 b
  let finish := frame plan 256 c
  for start in [0,first.size,first.size+middle.size] do
    for offset in [0,1,2,42,50,66,129,130,370] do
      let i := start + offset
      reject s!"frame at {start}, byte {offset}" (bs.set! i (bs[i]! ^^^ 1))
    let k := start + 130
    reject "noncanonical scalar" (bs.extract 0 k ++ Fp128.le 16 Fp128.q ++ bs.extract (k+16) bs.size)
  if (read? plan 256 {st with claim := .zero} bs).isSome ||
      (read? plan 256 {st with cm := Vector.replicate 16 0} bs).isSome then
    throw (IO.userError "unauthorized caller scope accepted")
  reject "257-byte prefix below overall cap"
    (first ++ (middle.set! 0 1).push 0 ++ finish)
  reject "trailing byte below overall cap" (bs.push 0)
  reject "overall cap" (ByteArray.mk (Array.replicate (bound plan 256 + 1) 0))
  for n in [0,1,2,65,129,385,386,387,1028,bs.size-1] do
    reject s!"truncated at {n}" (bs.extract 0 n)

private def checkOne : IO Unit := do
  let p := Plan.one .d2048 .d256
  for cap in [0,1,255,256] do
    let b := ByteArray.mk (Array.replicate cap 0)
    let some m := ShellMessage.message? p cap ⟨0,by decide⟩ st b
      | throw (IO.userError "one-fold root")
    let some n := ShellMessage.message? p cap ⟨1,by decide⟩ st b
      | throw (IO.userError "one-fold terminal")
    let bs := encode p cap [m,n]
    unless width cap == (if cap < 256 then 1 else 2) &&
        bs.size == bound p cap && (read? p cap st bs).isSome &&
        (read? p cap st (bs.push 0)).isNone do
      throw (IO.userError s!"one-fold plan at cap {cap}")

run_cmd do
  checkBatch
  checkOne

end CryptixTest.CertiAkita.ShellFramesCases

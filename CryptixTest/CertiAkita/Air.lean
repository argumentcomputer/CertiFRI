import Cryptix.CertiAkita.AirExample
import Cryptix.CertiAkita.AirPublicProver
import Lean

/-!
# Public trace replay and negative controls

Read the reference proof, reconstruct the one opening request and check
the disclosed grid and all transmitted targets. The native replay command
also regenerates the proof and recomputes the original commitment.
-/

namespace CryptixTest.CertiAkita.Air

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Example

private def flip (b : ByteArray) (i : Nat) : ByteArray :=
  b.set! i (b[i]! ^^^ 1)

private def check (frame : ByteArray) : IO Unit := do
  let b := Disclosure.prefixBytes frame
  let opening := Disclosure.openingBytes frame
  let g := grid rows
  unless frame.size == 44108 && b.size == 11340 && opening.size == 32768 &&
      padded g && Disclosure.decode? opening == some g && Disclosure.encode? g == some opening do
    throw (IO.userError "public trace layout")
  let some p := parse? 9 b | throw (IO.userError "AIR parse")
  unless p.encode == b && p.tree.size == 8796 && p.nonces.size == 40 &&
      p.rounds.size == 1476 && p.targets.length == 32 do
    throw (IO.userError "noncanonical AIR prefix")
  let some req := request? 9 context commitment b | throw (IO.userError "AIR reduction")
  let result : Ext :=
    ⟨159630301102638800738734875668541606448,51723514556525766297593967617893863854⟩
  unless req.point.length == 14 && req.value == result &&
      req.value == eval req.point (packed 9 (asTrace g)) &&
      p.targets == (List.range 32).map (row (req.point.take 9) (asTrace g)) do
    throw (IO.userError "wrong packed opening, targets or coordinate order")
  let exact : Check := fun cm r bs => cm == commitment && r == req && bs == opening
  let accept := fun x => OuterAir.verify 9 context commitment x opening exact
  unless accept b do throw (IO.userError "the expected opening was not requested")
  if OuterAir.verify 9 context commitment b opening (fun _ _ _ => false) ||
      OuterAir.verify 9 context commitment b (flip opening 0) exact ||
      (request? 9 context (Vector.replicate 16 0) b).isSome ||
      (request? 9 {context with anchor := .zero} commitment b).isSome ||
      (request? 9 {context with alpha := 1} commitment b).isSome ||
      (request? 9 {context with beta := Ext.u} commitment b).isSome ||
      (request? 8 context commitment b).isSome ||
      (parse? 253 .empty).isSome || accept (b.push 0) ||
      accept (b.extract 0 (b.size-1)) then
    throw (IO.userError "accepted changed commitment, challenge, endpoint or framing")
  let nonces := (List.range 10).map (fun i => 8796+4*i) ++
    (List.range 9).map (fun i => 8836+164*i+160) ++ [11336]
  let targets := (List.range 32).map (fun i => 10312+32*i)
  for i in nonces ++ targets ++ [0,32,8795,8836,10311] do
    if accept (flip b i) then throw (IO.userError s!"accepted change at byte {i}")
  for i in [10312,10328,11320] do
    if (parse? 9 (b.extract 0 i ++ le 16 q ++ b.extract (i+16) b.size)).isSome then
      throw (IO.userError "noncanonical field word")
  for j in [30,31] do
    let some changed := Disclosure.decode? (flip opening (j*512*2))
      | throw (IO.userError "bad control")
    if padded changed then throw (IO.userError "ignored a padding column")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  check (← IO.FS.readBinFile (dir / "vectors" / "air_public.bin"))

end CryptixTest.CertiAkita.Air

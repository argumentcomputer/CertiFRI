import Cryptix.CertiAkita.CommitBindingEvidence
import Cryptix.CertiAkita.AirExample
import Lean

/-!
# Rejecting spurious commitment evidence

A matching disclosure is never evidence against any of the four maps.
Test the real public fixture and both ends of each digit alphabet.
-/

namespace CryptixTest.CertiAkita.CommitBinding

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.Fp128.CommitBinding
open Cryptix.CertiAkita.OuterAir

private def stages : List Stage := [.a,.b,.first,.last]

#guard stages.map (fun t => (t.width, t.dimension, t.radius)) ==
  [(52,512,512), (344,64,4), (2048,32,1), (256,16,1)]

private def constant (stage : Stage) (v : F) : Input stage := fun _ _ => v

private def check (s : Disclosure.Setup) (frame : ByteArray) : IO Unit := do
  let g := grid Example.rows
  unless Disclosure.decode? (Disclosure.openingBytes frame) == some g &&
      (Disclosure.stage? s g frame).isNone &&
      (Disclosure.stage? s g (frame.push 0)).isNone &&
      (Disclosure.stage? s g (frame.extract 0 (frame.size-1))).isNone do
    throw (IO.userError "wrong classification for public disclosure")
  for stage in stages do
    let zero := constant stage 0
    let m := Fin.ofNat q stage.radius
    let tooHigh := constant stage m
    let tooLow := constant stage (-m-1)
    unless (Disclosure.evidence? s g frame stage).isNone &&
        !(Evidence.check s (stage := stage) ⟨zero,zero⟩) &&
        !(Evidence.check s (stage := stage) ⟨tooHigh,zero⟩) &&
        !(Evidence.check s (stage := stage) ⟨zero,tooLow⟩) do
      throw (IO.userError s!"unexpected bounded evidence for {repr stage}")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  let some s := setup? seed | throwError "matrix sampler exhausted"
  check s (← IO.FS.readBinFile (dir / "vectors" / "air_public.bin"))

end CryptixTest.CertiAkita.CommitBinding

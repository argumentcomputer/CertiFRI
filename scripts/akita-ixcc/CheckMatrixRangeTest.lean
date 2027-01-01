import Ix.Cert.Akita.MatrixRange

/-! Honest and adversarial stdin controls for the experimental range reduction. -/

set_option autoImplicit false
open Ix.Cert.Akita.Wide.MatrixRange

private def flipByte (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "CheckMatrixRangeTest FRAME")
  let input ← IO.FS.readBinFile path
  let some f := read? input | throw (IO.userError "invalid canonical frame")
  unless encode f == input && checkRangeRequest input do
    throw (IO.userError "honest range request rejected")
  let ext := input.size - f.extension.size - f.proof.size
  let proof := ext + f.extension.size
  IO.println s!"Range request checked, stdin={input.size} bytes. Five evaluations remain open."
  (← IO.getStdout).flush
  for i in [0,8,12,25,ext+9,ext+264,proof,proof+4,input.size-1] do
    if checkRangeRequest (flipByte input i) then throw (IO.userError s!"accepted mutation at {i}")
    IO.println s!"Rejected mutation at {i}"
    (← IO.getStdout).flush
  if checkRangeRequest (input.push 0) then throw (IO.userError "accepted trailing byte")
  IO.println "Rejected all ten controls."

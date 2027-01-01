import Ix.Cert.Akita.MatrixStdin

/-! Replay one canonical challenge-request frame and altered inputs. -/

set_option autoImplicit false
open Ix.Cert.Akita.Wide.MatrixStdin

private def flipByte (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "CheckMatrixStdinTest FRAME")
  let stdin ← IO.FS.readBinFile path
  let some f := read? stdin | throw (IO.userError "stdin parser rejected frame")
  unless encode f == stdin && verify stdin do
    throw (IO.userError "matrix request rejected")
  let start := 49 + f.key.size
  for bad in [flipByte stdin 0,stdin.set! 8 2,flipByte stdin 9,flipByte stdin 41,
      flipByte stdin 45,flipByte stdin 49,flipByte stdin start,flipByte stdin (start+280),
      stdin.extract 0 (stdin.size-1),stdin.push 0] do
    if verify bad then throw (IO.userError "accepted changed input")
  IO.println s!"stdin={stdin.size} request={f.bytes.size} accepted=true rejected_controls=10"
  IO.println "Request only. The first-fold response remains unauthenticated."

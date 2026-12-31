import Cryptix.CertiAkita.OuterPinned

/-!
Produce the public 22-round transcript in Lean and compare every byte
with the independent Python fixture. Run from the repository root.
-/

open Cryptix.CertiAkita.OuterPinned

def main : IO Unit := do
  let expected ← IO.FS.readBinFile "CryptixTest/CertiAkita/vectors/outer_q2.bin"
  let start ← IO.monoMsNow
  let some proof := prove? 10000 | throw (IO.userError "grinding exhausted")
  let built ← IO.monoMsNow
  unless proof == expected do throw (IO.userError "transcript differs")
  unless verify proof do throw (IO.userError "sum-check failed")
  let done ← IO.monoMsNow
  IO.println s!"outer sum-check rounds={rounds} bytes={proof.size} exact_match=true"
  IO.println s!"prove_ms={built-start} verify_ms={done-built}"

import Cryptix.CertiAkita.QuadSuccessorTransport

/-! Check the byte-for-byte transport against a public CPU run. -/

set_option autoImplicit false
open Cryptix.CertiAkita
open QuadSuccessor.Transport

private def check (dir : System.FilePath) : IO Unit := do
  let raw ← IO.FS.readBinFile (dir / "tail.bin")
  let short ← IO.FS.readBinFile (dir / "tail-packed.bin")
  let some restored := unpack? short | throw (IO.userError "restore failed")
  let some encoded := pack? raw | throw (IO.userError "pack failed")
  unless restored == raw && encoded == short && short.size + 3729 == raw.size do
    throw (IO.userError "transport mismatch")
  let invalid := short.set! (last-1) (short[last-1]! ||| 128)
  let report := raw.extract 0 4 ++ Fp128.le 11 (LinkWire.reportBound+2^77) ++ raw.extract 15 raw.size
  let moment := raw.extract 0 LinkWire.momentsStart ++ Fp128.le 16 (2^91) ++
    raw.extract (LinkWire.momentsStart+16) raw.size
  unless (unpack? invalid).isNone && (unpack? (short.set! 0 0)).isNone &&
      (unpack? (short.push 0)).isNone && (pack? report).isNone && (pack? moment).isNone do
    throw (IO.userError "noncanonical or oversized input accepted")
  IO.println s!"tail={raw.size} packed={short.size} exact round trip and five controls passed"

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "CheckAkitaTransport DIRECTORY...")
  for dir in args do check dir

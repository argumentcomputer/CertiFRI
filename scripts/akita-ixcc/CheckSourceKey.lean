import Ix.Prover.KeyLean
import Ix.Cert.Akita.Admission

/-!
# Check the dynamic aggregation-v7 verifying key from the Ix compiler

This CPU test compares the canonical program key to all three deployed
identifiers before reporting the fixed-key and numeric tests. It does
not assume that any particular proof fits the proposed batch bounds.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Binding
open Ix.Cert.MultiStark.V7PureVerifier
open Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark

private def check (vk : ByteArray) : IO Unit := do
  let some k := decodeV7Key vk | throw (IO.userError "source key refused by the Ix verifier")
  let sys := Profile.capped k.sys
  let bounds : BatchBounds := ⟨1,1,0,18,2^30,2^29⟩
  let address := Cryptix.B2M16.root vk
  IO.println s!"key bytes {vk.size}, B2M16 {address.toHex}"
  IO.println s!"circuits {sys.circuits.size}, max log degree {sys.maxLogDegree}, queries {sys.fri.numQueries}"
  IO.println s!"log blowup {sys.fri.logBlowup}, max log arity {sys.fri.maxLogArity}"
  IO.println s!"widest matrix {Admissible.maxWidthBound sys 5}, max openings {Admissible.maxOpeningsBound sys}"
  for root in [Root.dynamicA,Root.dynamicC] do
    let some pins := pins? root | throw (IO.userError "no program key pins")
    unless checkKey root pins vk do throw (IO.userError s!"{repr root} failed program key check")
    let some allowed := allowed? root pins | throw (IO.userError "missing machine identity")
    unless allowed.size == 144 do throw (IO.userError "unexpected machine identity length")
    IO.println s!"{repr root} matches pinned key and machine identity"
  let key := FixedKey.check sys bounds
  let prepared := Profile.prepared k.sys bounds
  IO.println s!"fixed system {key}, round budget {prepared}"
  unless key && prepared do throw (IO.userError "failed fixed system or numeric round check")
  let some pin := pins? .fixedC | throw (IO.userError "missing fixed-C pin")
  if checkKey .fixedC pin vk then throw (IO.userError "dynamic key accepted as fixed C")
  if checkKey .dynamicA pin vk then throw (IO.userError "swapped key pin accepted")
  if FixedKey.check sys {bounds with len := 2^64} then
    throw (IO.userError "oversized length bound accepted")

def main (args : List String) : IO Unit := do
  let vk ← match args with
    | [] | ["--emit",_] => do
      let (_,vk) ← IO.ofExcept Ix.FormalKeyLean.Program.aggregationV7.v7KeyBytes
      pure vk
    | [file] => IO.FS.readBinFile file
    | _ => throw (IO.userError "CheckSourceKey [--emit NEW_FILE | dynamic-aggregation.vk]")
  check vk
  if let ["--emit",file] := args then
    if ← (System.FilePath.mk file).pathExists then throw (IO.userError "output exists")
    IO.FS.writeBinFile file vk

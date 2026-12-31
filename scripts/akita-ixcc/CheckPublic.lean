import IxCCCorrect.Ep1Bridge.CellsShipped

/-!
# Route D consumer for the quantified APQ2 example

The theorem carries the finite quantum games and their proofs. Use
a separate bounded allowance for that reusable artifact. The input
frame bound remains in the executable. Four pins must be supplied
by the caller. Only full verification returns exit code zero.
-/

open IxCC IxCC.Correct.Ep1Bridge

private def pinsOf (target env digest spec : String) : Option Pins := do
  guard ([target,env,digest,spec].all (fun s => s.length == 128))
  return ⟨← Ixon.Address.fromString target, ← Ixon.Address.fromString env,
    ← Ixon.Address.fromString digest, ← Ixon.Address.fromString spec⟩

private def executableLimits := { Src.KernelFront.defaultLimits with
  maxRecords := 65536, maxBlobs := 65536, maxTotalBytes := 160 * 1024 * 1024 }

private def proofLimits := { Src.KernelFront.defaultLimits with
  maxRecords := 65536, maxBlobs := 65536, maxTotalBytes := 192 * 1024 * 1024,
  maxRecordBytes := 8 * 1024 * 1024 }

private def fitsFile (name : String) (limit : Nat) : IO Bool := do
  return (← (System.FilePath.mk name).metadata).byteSize.toNat ≤ limit

def main (args : List String) : IO UInt32 := do
  let [elf,bin,thm,target,env,digest,spec] := args
    | IO.eprintln "CheckPublic.lean (ELF|--closures-only) BIN.ixe THM.ixe TARGET ENV THM_B2M16 THEOREM"
      return 2
  let some pins := pinsOf target env digest spec
    | IO.eprintln "Four 64-byte pins in hex are required"
      return 2
  unless (← fitsFile bin executableLimits.maxTotalBytes) &&
      (← fitsFile thm proofLimits.maxTotalBytes) do
    IO.eprintln "APQ2 executable or theorem closure exceeds its allowance"
    return 3
  let code ← IO.FS.readBinFile bin
  let proof ← IO.FS.readBinFile thm
  if elf == "--closures-only" then
    let some _ := verifyClosures pins code proof executableLimits proofLimits
      | IO.eprintln "Route D rejected the APQ2 pins or closures"
        return 3
    IO.println "Checked the APQ2 theorem and executable closures only. ELF and ABI checks remain."
    return 5
  let executable ← IO.FS.readBinFile elf
  let some _ := Cells.verify pins executable code proof none executableLimits proofLimits
    | IO.eprintln "Route D rejected the APQ2 artifact"
      return 3
  IO.println s!"Verified APQ2 ELF {Ixon.Address.b2m16Pure executable}"
  IO.println s!"Target {pins.target} in environment {pins.env}"
  IO.println s!"Theorem {pins.spec} in closure {pins.theoremDigest}"
  IO.println "An accepting modeled execution implies the pinned theorem on the same stdin."
  return 0

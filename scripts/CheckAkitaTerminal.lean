import CryptixProofs.CertiAkita.RepeatedExample

/-!
# Replay the cap-one reference packet

Run with `lake env lean --run ../scripts/CheckAkitaTerminal.lean` from
Proofs/. The optional `--export DIR` creates a new directory for the two
public fixtures. Use `--check DIR` to compare a saved pair. Both oracles
are deterministic test inputs. Neither file is an Ix envelope.
-/

open Cryptix.CertiAkita
open Cryptix.CertiAkita.OracleReplay.Tagged.Example

private def extra (x : TerminalBatch.Key params 1 × Fin 264) : TerminalBatch.Word :=
  (Fin.ofNat _ (3*x.2.val+1), Fin.ofNat _ (5*x.2.val+2))

private def verify (bs : ByteArray) :=
  TerminalBatch.verifyPacket params oracle 0 point 0 264 extra bs

private def generate : IO ByteArray := do
  let some solved := TerminalBatch.extractBytes? params oracle 0 point 0 bytes
    | throw (IO.userError "failed to extract the reference terminal")
  unless (List.finRange solved.1.params.count).all
      (fun i => solved.2.source i == (0,0)) do
    throw (IO.userError "unexpected extracted block")
  let some packet := TerminalBatch.augment? params oracle 0 point 0 264 extra bytes solved.2.table
    | throw (IO.userError "reference augmentation failed")
  unless bytes.size == 3247 && packet.size == 6415 &&
      TerminalPacket.prefix params 1 packet == bytes && verify packet do
    throw (IO.userError "reference verification or byte count failed")
  let probes := [0, bytes.size-1, bytes.size, bytes.size + 12 * 132, packet.size-1]
  for i in probes do
    if verify (packet.set! i (packet[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted mutation at byte {i}")
  if verify (packet.push 0) || verify (packet.extract 0 (packet.size - 1)) then
    throw (IO.userError "accepted a packet with the wrong size")
  IO.println s!"original={bytes.size} repeated={packet.size} slots=264 blocks={solved.1.params.count}"
  IO.println "extracted=true prefix_preserved=true accepted=true rejected_mutations=7"
  return packet

def main (args : List String) : IO Unit := do
  let packet ← generate
  match args with
  | [] => pure ()
  | ["--export", root] =>
    let dir := System.FilePath.mk root
    if ← dir.pathExists then throw (IO.userError "output directory already exists")
    IO.FS.createDir dir
    IO.FS.writeBinFile (dir / "opening.bin") bytes
    IO.FS.writeBinFile (dir / "repeated.bin") packet
  | ["--check", root] =>
    let dir := System.FilePath.mk root
    let a ← IO.FS.readBinFile (dir / "opening.bin")
    let b ← IO.FS.readBinFile (dir / "repeated.bin")
    unless a == bytes && b == packet && verify b do
      throw (IO.userError "saved terminal fixtures differ from the checked example")
    IO.println "matched_saved_bytes=true"
  | _ => throw (IO.userError "expected no arguments, --export DIR or --check DIR")

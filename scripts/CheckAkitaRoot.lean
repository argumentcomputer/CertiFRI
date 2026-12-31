import CryptixProofs.CertiAkita.RootExample
import CryptixTest.CertiAkita.RootVerifier

/-!
# Check the public AKR1 disclosure fixtures

Run in Proofs/. The fixtures use deterministic oracle functions for
reproducibility. Neither is an Ix envelope. These are public inputs,
including every recovered source entry.
-/

open Cryptix.CertiAkita

namespace Reference

open OracleReplay.Tagged.Example

def check (packet : ByteArray) : IO Unit := do
  unless packet.size == 32735 && verifyDisclosure packet do
    throw (IO.userError "cap-one certificate or coverage failed")
  let some out := RootBatch.extract? params oracle 0 point 0 4 273 rootDraw packet
    | throw (IO.userError "could not extract the cap-one source")
  let source := (List.range 8).map fun i => (out.source.table i).val
  unless RootPacket.prefix params 1 packet == bytes &&
      source == List.replicate 8 0 && Params.value out.source.table point == 0 do
    throw (IO.userError "cap-one source or original opening differs")
  IO.println s!"q=131071 bytes={packet.size} source={source} value=0"

end Reference

namespace Nonzero

open CryptixTest.CertiAkita.RootVerifier

def check (bs : ByteArray) : IO Unit := do
  let cm := p.commit f
  let v := Params.value f r
  let verify := RootBatch.verifyPacket p o cm r v cap k G
  unless bs.size == 2360 && verify bs do
    throw (IO.userError "nonzero certificate failed")
  let some out := RootBatch.extract? p o cm r v cap k G bs
    | throw (IO.userError "could not recover blocks from disjoint pairs")
  let recovered := (List.range 8).map fun i => (out.source.table i).val
  let images := fun i => R.dot p.width (R.pair p.setup) (out.source.block i)
  let partials := fun i => Source.project p.n r.pos (out.source.block i)
  unless recovered == [1,2,3,4,5,6,7,8] && Params.value out.source.table r == v &&
      p.payload images == cm && p.payload partials == out.original.proof.opening do
    throw (IO.userError "recovered source, payloads or evaluation differ")
  let orig := RootPacket.prefix p o.tries bs
  unless Wire.verifyOpeningBytes p o cm r v orig do
    throw (IO.userError "original verifier rejected the prefix")
  let start := 4 + orig.size
  for i in [0,4,start,start + 8*269,bs.size-1] do
    if verify (bs.set! i (bs[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted a change at byte {i}")
  if verify (bs.push 0) || verify (bs.extract 0 (bs.size-1)) || verify (bs.set! 4 2) ||
      RootBatch.verifyPacket p o cm r (v+1) cap k G bs then
    throw (IO.userError "accepted wrong length or value")
  let constant : RootBatch.Draw p o.tries k := fun _ => (0,10)
  let some repeated := RootBatch.augment? p o f r cap k constant orig
    | throw (IO.userError "generation of the incomplete-coverage control failed")
  unless RootBatch.verifyPacket p o cm r v cap k constant repeated &&
      !(RootBatch.verifyCovered p o cm r v cap k constant repeated) &&
      (RootBatch.extract? p o cm r v cap k constant repeated).isNone do
    throw (IO.userError "unexpected result for incomplete coverage")
  IO.println s!"q=13 bytes={bs.size} source={recovered} value={v.val}"
  IO.println "payloads_match=true disjoint_pairs=true rejected_mutations=9 coverage_control=true"

end Nonzero

def main (args : List String) : IO Unit := do
  let zero := OracleReplay.Tagged.Example.rootPacket
  let nonzero := CryptixTest.CertiAkita.RootVerifier.packet
  let (a,b) ← match args with
  | [] => pure (zero,nonzero)
  | ["--export", root] => do
    let dir := System.FilePath.mk root
    if ← dir.pathExists then throw (IO.userError "output directory already exists")
    IO.FS.createDir dir
    IO.FS.writeBinFile (dir / "cap-one.akr") zero
    IO.FS.writeBinFile (dir / "disjoint.akr") nonzero
    pure (zero,nonzero)
  | ["--check", root] => do
    let dir := System.FilePath.mk root
    pure (← IO.FS.readBinFile (dir / "cap-one.akr"), ← IO.FS.readBinFile (dir / "disjoint.akr"))
  | _ => throw (IO.userError "expected no arguments, --export DIR or --check DIR")
  Reference.check a
  Nonzero.check b
  unless a == zero && b == nonzero do
    throw (IO.userError "fixture bytes differ from deterministic generation")

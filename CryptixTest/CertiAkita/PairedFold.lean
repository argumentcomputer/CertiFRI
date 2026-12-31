import CryptixTest.CertiAkita.FirstFold
import Cryptix.CertiAkita.PairedWire

/-!
# AFQ2 wire, lane ordering and work checks

Both response populations are independently bounded. The two-byte
little-endian size covers just the second response. The work check is
performed on the statement and nonce after decoding. These tests avoid
repeating the native verifier's matrix multiplications under elaboration.
-/

namespace CryptixTest.CertiAkita.FoldCases

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir

private def rejectPair (label : String) (b : ByteArray) : IO Unit := do
  if (Paired.decode? b).isSome then throw (IO.userError s!"AFQ2 accepted {label}")

private def parsePair (label : String) (b : ByteArray) : IO Paired.Proof := do
  let some p := Paired.decode? b | throw (IO.userError s!"AFQ2 rejected {label}")
  unless Paired.encode p == b do throw (IO.userError s!"AFQ2 failed to re-encode {label}")
  return p

private def checkLanes (b : ByteArray) (p : Paired.Proof) : IO Unit := do
  let some req := Work.request? 9 Example.context Example.commitment p.pre
    | throw (IO.userError "AFQ2 AIR replay")
  let some point := QuadraticRoot.Point.ofCoords? req.point
    | throw (IO.userError "AFQ2 point length")
  let ticket := Paired.ticket Example.commitment req point p
  let h := Paired.answers Paired.blake ticket
  let left := Paired.left h
  let right := Paired.right h
  unless (Paired.input (ticket,16)).size == 17701 &&
      Sparse.encodeCandidate (left.get 0) == 0xecac85a88436bc5e2ad8200a6d71e18b &&
      Sparse.encodeCandidate (left.get 7) == 0xcda378ffa46a1300636a3098bb03a43f &&
      Sparse.encodeCandidate (right.get 0) == 0x2cb6156e8d2a88e0a95ca2791fe54cd7 &&
      Sparse.encodeCandidate (right.get 7) == 0x5dd8085538aa9427235011d6a84e5273 &&
      (h 16).toBytes ==
        le 64 0x2ae2deedb954b988c772da1a73f5a4b701faee7924fd5717ffeb7e8d68aa56d349ab60f741d6c2d75d967eeb5f0a7d07826e9a73ff6a1f066a5d27db0ef5 &&
      Paired.work (h 16) && !(Paired.work (h 15)) do
    throw (IO.userError "AFQ2 unexpected left, right or work challenge")
  -- The effective work threshold is the top 18 bits of the last word.
  let last : UInt64 := 2^46
  unless Paired.work ⟨1,2,3,4,5,6,0xffffffffffffffff,last-1⟩ &&
      !Paired.work ⟨0,0,0,0,0,0,0,last⟩ do
    throw (IO.userError "AFQ2 work threshold")
  for i in [4,21130,87179] do
    let bad ← parsePair s!"changed work input at {i}" (flip b i)
    let changed := Paired.ticket Example.commitment req point bad
    if Paired.work (Paired.blake (changed,16)) then
      throw (IO.userError s!"AFQ2 work accepted changed input at {i}")

private def checkLengths (b : ByteArray) (p : Paired.Proof) : IO Unit := do
  let tail := b.extract 11348 b.size
  unless Paired.lengthOf tail == 9780 && tail.extract 0 2 == ⟨#[0x34,0x26]⟩ &&
      tail == Paired.tail p.first p.second do
    throw (IO.userError "AFQ2 second response length")
  for n in [0,1,51,52,9779,9781,9782,0x3426,65535] do
    rejectPair s!"wrong second length {n}" (patch b 11348 (Paired.lengthCode n))
  -- Different legal lengths prevent a misplaced first-response size
  -- from passing just because the fixture has two equal lengths.
  let small := Paired.encode {p with second := Vector.replicate 52 QuadraticResponse.zero}
  let parsed ← parsePair "short second response" small
  unless small.extract 11348 11350 == ⟨#[52,0]⟩ &&
      QuadraticResponse.active parsed.second == 0 && parsed.first.z == p.first.z do
    throw (IO.userError "AFQ2 did not honor the second-response boundary")
  let before := b.extract 0 11348 ++ Paired.lengthCode 52 ++ zeros 52 ++
    b.extract 21130 87178 ++ FirstFold.tag false
  let dense := FirstFold.words p.first.partials
  let bad := before ++ dense ++ zeros 52
  unless bad.size == 93887 do throw (IO.userError "AFQ2 dense control size")
  rejectPair "redundant dense D" bad
  let alt ← parsePair "nonconstant dense D" (before ++ flip dense 32 ++ zeros 52)
  if FirstFold.compact alt.first.partials then
    throw (IO.userError "AFQ2 nonconstant partials read as compact")

private def pairedLimit (p : Paired.Proof) : IO Unit := do
  let packet := fun n => Paired.encode {p with second := columns (p.second.get 0) n}
  let fits := packet 10
  let over := packet 11
  unless fits.size == 99647 && over.size == 100863 &&
      (Paired.decodeTail? (over.extract 11348 over.size)).isSome do
    throw (IO.userError "AFQ2 malformed budget controls")
  let _ ← parsePair "18 active columns across both responses" fits
  rejectPair "19 active columns across both responses" over

private def paired (b direct old : ByteArray) : IO Unit := do
  let p ← parsePair "checked vector" b
  unless b.size == 97215 && b.extract 0 4 == "AFQ2".toUTF8 &&
      Cryptix.Sha3.sha3_256 b ==
        le 32 0xc107e38b6dc56bc173bfcacba5352f1ff7c1e1fb20f98fea3cd2f63c26629229 &&
      p.nonce.val == le 4 26331 && p.pre == FirstFold.air direct &&
      b.extract 21130 87435 == direct.extract 11344 77649 &&
      FirstFold.compact p.first.partials && b[87178]? == some 1 &&
      QuadraticResponse.sparseEncode p.second == b.extract 11350 21130 &&
      QuadraticResponse.sparseEncode p.first.z == b.extract 87435 b.size &&
      responseShape p.first.z && responseShape p.second && p.first.z != p.second do
    throw (IO.userError "AFQ2 public vector, shared input or response order")
  checkLanes b p
  checkLengths b p
  pairedLimit p
  rejectPair "AFQ1" direct
  rejectPair "old disclosure" old
  rejectPair "relabelled AFQ1" (patch direct 0 Paired.header)
  rejectPair "wrong header" (flip b 3)
  if FirstFold.admitted b then throw (IO.userError "AFQ1 admitted AFQ2 header")
  for n in [0,4,7,11348,11349,21129,87178,87434,b.size-1] do
    rejectPair s!"truncated frame at {n}" (b.extract 0 n)
  rejectPair "trailing byte" (b.push 0)
  rejectPair "frame at strict cap" (b ++ zeros (100000-b.size))
  rejectPair "unknown D tag" (b.set! 87178 2)
  for i in [21130,21642,87179] do
    rejectPair s!"noncanonical field at {i}" (patch b i (le 16 q))
  for i in [11350,87435] do
    rejectPair s!"invalid response tag at {i}" (b.set! i 2)
    rejectPair s!"out-of-range digit at {i}" (digit b i (2*QuadraticResponse.cap+1))
    rejectPair s!"explicit zero at {i}"
      (patch b (i+1) (QuadraticResponse.columnBytes QuadraticResponse.zero))
  for i in [21129,b.size-1] do
    rejectPair s!"unknown final tag at {i}" (b.set! i 255)

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  paired (← IO.FS.readBinFile (dir / "vectors" / "paired_fold.bin"))
    (← IO.FS.readBinFile (dir / "vectors" / "first_fold.bin"))
    (← IO.FS.readBinFile (dir / "vectors" / "air_public.bin"))

end CryptixTest.CertiAkita.FoldCases

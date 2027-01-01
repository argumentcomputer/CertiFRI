import Cryptix.CertiAkita
import CryptixTest.CertiAkita.ColumnCheck
import CryptixTest.CertiAkita.Interactive
import CryptixTest.CertiAkita.Recursion
import CryptixTest.CertiAkita.RustQuickstart
import CryptixTest.CertiAkita.Book
import CryptixTest.CertiAkita.Linked
import CryptixTest.CertiAkita.Quad
import CryptixTest.CertiAkita.MatrixRequest
import CryptixTest.CertiAkita.QuadSuccessor
import CryptixTest.CertiAkita.FoldExtract
import CryptixTest.CertiAkita.FoldRows
import CryptixTest.CertiAkita.FusedTree
import CryptixTest.CertiAkita.TerminalExtract
import CryptixTest.CertiAkita.TerminalSolve
import CryptixTest.CertiAkita.TerminalPacket
import CryptixTest.CertiAkita.TerminalVerifier
import CryptixTest.CertiAkita.RootPacket
import CryptixTest.CertiAkita.RootVerifier
import CryptixTest.CertiAkita.WhirCandidates
import Cryptix.CertiWHIR.Zkml.JaggedPcs
import Cryptix.CertiWHIR.Zkml.ThalerSumcheck
import CryptixTest.CertiAkita.Fp128Ext
import CryptixTest.CertiAkita.UnitShell
import CryptixTest.CertiAkita.OuterPinned
import CryptixTest.CertiAkita.OuterGoldilocks
import CryptixTest.CertiAkita.OuterLogUp
import CryptixTest.CertiAkita.OuterGkr
import CryptixTest.CertiAkita.Shallow
import CryptixTest.CertiAkita.OuterBlake
import CryptixTest.CertiAkita.OuterCompression
import CryptixTest.CertiAkita.OuterHash
import CryptixTest.CertiAkita.OuterV2
import CryptixTest.CertiAkita.OuterV2Table
import CryptixTest.CertiAkita.OuterV2Cache
import CryptixTest.CertiAkita.Air
import CryptixTest.CertiAkita.AirDisclosure
import CryptixTest.CertiAkita.AirLeaf
import CryptixTest.CertiAkita.AirGates
import CryptixTest.CertiAkita.HashPrefix
import CryptixTest.CertiAkita.AirWork
import CryptixTest.CertiAkita.CommitBinding
import CryptixTest.CertiAkita.QuadraticRoot
import CryptixTest.CertiAkita.AirBudget
import CryptixTest.CertiAkita.AirWorkRoot
import CryptixTest.CertiAkita.QuadraticResponse
import CryptixTest.CertiAkita.FirstFold
import CryptixTest.CertiAkita.PairedFold
import CryptixTest.CertiAkita.ParamCert
import CryptixTest.CertiAkita.PairedPublic
import CryptixTest.CertiAkita.PairedPublicProver
import CryptixTest.CertiAkita.PairedPublicCert
import CryptixTest.CertiAkita.Coordinate
import CryptixTest.CertiAkita.ShellRow
import CryptixTest.CertiAkita.ShellMessage
import CryptixTest.CertiAkita.ShellMatrixBytes
import CryptixTest.CertiAkita.ShellFrames
import CryptixTest.CertiAkita.ShellRepack
import CryptixTest.CertiAkita.ShellPath
import CryptixTest.CertiAkita.V7Prefix

/-!
# CertiAkita transcript, retry and encoding checks

The challenge test uses Python hashlib SHAKE256. The end-to-end test uses
the actual prover and byte verifier with an independently supplied point
and claimed evaluation. These are small functional examples.
-/

namespace CryptixTest.CertiAkita

open Cryptix.CertiAkita

-- Three columns of two rows, followed by a zero column. The row
-- evaluation at 2 gives [3,5,7,0]. A change to column 1 disappears
-- exactly on s₀ = 0 or s₁ = 1, hence 13 + 13 - 1 of the 169 points.
private def checkColumns : Bool :=
  let table := fun i => if i < 6 then Fin.ofNat 13 (i+1) else 0
  let values : Vector (Fin 13) 3 := #v[3,5,7]
  let altered := values.set 1 6
  let samples := ColumnBatch.draws 13 2
  let agrees := fun v s =>
    mle (2 :: s) table == ColumnBatch.expected s (ColumnBatch.padded v)
  samples.length == 169 && samples.all (agrees values) &&
    samples.countP (agrees altered) == 25 &&
    ColumnBatch.expected [4,5] (ColumnBatch.padded values) == 7

#guard checkColumns

-- Compare the real zkML headers before any version byte is read.
open Cryptix.CertiWHIR.Zkml in
#guard
  let existing := [openWeightHeader, privateWeightHeader, thalerOpenHeader,
    thalerPrivateHeader, thalerBatchedHeader, jaggedPcsHeader, weightBindingHeader]
  let tags := existing.map (fun h => h.data.toList.take 2) ++ [directPrefix, blindedPrefix]
  tags == (List.range 9).map (fun i => [0xF9, (i+6).toUInt8])

#guard certiAkitaV7Fp128 == [0xF9, 0x0D, 0x00, 0x07]
#guard certiAkitaV7Fp128Zk == [0xF9, 0x0E, 0x00, 0x07]

private def seed := ByteArray.mk (Array.ofFn (n := 32) (fun i => i.val.toUInt8))

-- Regenerate these challenges with vectors/transcript.py.
private def vec (a b : Nat) := (List.range 64).map fun i =>
  (⟨Fin.ofNat 17 (i+a), Fin.ofNat 17 (i+b)⟩ : R 17)

private def index (x : R 17) : Nat :=
  if x = ⟨1,0⟩ then 0 else if x = ⟨-1,0⟩ then 1 else if x = ⟨0,1⟩ then 2
  else if x = ⟨0,-1⟩ then 3 else 4

private def checkOracle : Bool := Id.run do
  let some (p,o) := Shake.setup? 17 seed 1 8 4 | return false
  if (List.range 16).map p.setup != [5,8,14,11,4,11,4,9,10,9,7,5,5,3,11,14] then return false
  let (roots,s) := o.start ⟨1,2⟩ ⟨3,4,[5]⟩ 6 ⟨7,8⟩
  if [index (roots 0),index (roots 1)] != [3,3] then return false
  let ((α,t0,t1),s) := o.bindImages s (vec 0 1)
  if α != 5 || t0 != [15,15,14,1,1,1,7,1] || t1 != [0,6,3,13] then return false
  let (vs,s) := Oracle.replayRounds o.range s (List.replicate 8 ⟨2,3⟩)
  if vs != [11,7,7,15,13,4,0,11] then return false
  let ((z,g),s) := o.combine s 9
  if z != 9 || g != 16 then return false
  let (fs,s) := Oracle.replayRounds o.fused s (List.replicate 8 ⟨4,5,6⟩)
  if fs != [12,8,0,4,1,6,4,9] || !o.valid s then return false
  let tc := o.finish s 10 (vec 4 7) 3
  return (List.range 64).map (index ∘ tc) ==
    [0,3,1,1,0,3,2,2,3,0,2,3,3,0,2,3,1,0,3,0,1,2,3,0,3,3,0,2,2,2,1,0,
     0,3,1,0,2,2,0,0,1,3,2,1,3,1,1,0,0,1,2,2,0,0,2,3,0,0,0,0,1,2,2,0]

#guard checkOracle
#guard (Shake.setup? 17 .empty 1 8 4).isNone
#guard (Shake.setup? 2 seed 1 8 4).isNone
#guard (Shake.setup? 17 seed 1 8 0).isNone
#guard searchNonce (fun i => i == 3) 0 3 == none
#guard searchNonce (fun i => i == 3) 0 4 == some 3

private def point : Point 13 := ⟨2,3,[4]⟩
private def table (i : Nat) := Fin.ofNat 13 (i+1)
private def zeros := ByteArray.mk (Array.replicate 32 0)

/-- The first three terminal attempts miss the bound. Attempt 3 succeeds. -/
private def roundTrip : Bool := Id.run do
  let some (p,o) := Shake.setup? 13 zeros 1 4 10 | return false
  let cm := p.commit table
  let some bytes := Wire.openBytes? p o table point | return false
  let some a := Wire.decodeOpening p o bytes | return false
  let check := Wire.verifyOpeningBytes p o cm point
  let parse := Wire.decodeOpening p o
  return bytes.size == 172 && bytes.size == Wire.openingSize p o &&
    a.nonce == 3 && a.proof.opening == ⟨9,6⟩ && a.proof.sClaim == 5 &&
    a.proof.terminal.z0 == ⟨0,9⟩ && a.proof.terminal.z1 == ⟨11,12⟩ &&
    Wire.encodeOpening p o a == some bytes && check 12 bytes &&
    !(check 11 bytes) && !(check 12 (bytes.set! 0 2)) &&
    !(p.verifyOpening { o with valid := fun _ => false } cm point 12 a) &&
    !(check 12 (bytes.set! 171 0)) &&
    (parse (bytes.set! 0 10)).isNone && (parse (bytes.set! 1 13)).isNone &&
    (parse (bytes.extract 0 171)).isNone && (parse (bytes.push 0)).isNone &&
    (Wire.encodeOpening p o { a with nonce := 10 }).isNone &&
    (Wire.encodeOpening p o { a with proof.range := [] }).isNone &&
    (p.open? o table { point with blocks := [] }).isNone

#guard roundTrip

-- The nonce budget is exhausted before any response meets the cap.
private def aborts : Bool := Id.run do
  let some (p,o) := Shake.setup? 13 zeros 1 0 1 | return false
  return (p.open? o table point).isNone

#guard aborts

-- The modulus 257 needs two bytes. A scalar equal to 257 is noncanonical.
private def wide : Bool := Id.run do
  let p : Params 257 := ⟨fun _ => 1, 0, 5, 9, 4⟩
  let size := Wire.byteSize p
  let bytes := (ByteArray.mk (Array.replicate size 0)).set! 1 1
  let some π := Wire.decode p bytes | return false
  return π.opening == ⟨256,0⟩ && Wire.encode p π == some bytes &&
    (Wire.decode p (bytes.set! 0 1)).isNone

#guard wide

-- Scalar fixtures from akita/fixtures/jolt-field-cutover/{fields,malformed}.txt
-- at 3bb2915cf2d9064ce027b0d491f6df9517d7f5a6. Place two consecutive
-- residues in the local ring payload to exercise the actual parser.
private abbrev fp32 := 0xffffff9d
private abbrev fp64 := 0xffffffffffffffc5
private abbrev fp128 := 0xffffffffffffffffffffffff95dc7fe1

#guard Wire.decodeCommitment fp32 ⟨#[0x9c,0xff,0xff,0xff, 0x11,0xdc,0x95,0x5e]⟩ ==
  some ⟨-1, 0x5e95dc11⟩
#guard Wire.decodeCommitment fp64
  ⟨#[0xc4,0xff,0xff,0xff,0xff,0xff,0xff,0xff, 0x54,0x9f,0x5b,0x67,0xb0,0x45,0xdb,0x03]⟩ ==
  some ⟨-1, 0x03db45b0675b9f54⟩

private def maxAndRandom : ByteArray := ⟨#[
  0xe0,0x7f,0xdc,0x95,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,
  0x1d,0x88,0x00,0xd9,0x71,0x89,0x17,0x29,0xc9,0xd1,0x54,0xa4,0x49,0xf0,0xc9,0x59]⟩
#guard Wire.decodeCommitment fp128 maxAndRandom ==
  some ⟨-1, 0x59c9f049a454d1c929178971d900881d⟩
#guard Wire.encodeCommitment (⟨-1, 0x59c9f049a454d1c929178971d900881d⟩ : R fp128) == maxAndRandom
#guard (Wire.decodeCommitment fp128 (maxAndRandom.set! 0 0xe1)).isNone
#guard (Wire.decodeCommitment fp128 (maxAndRandom.push 0)).isNone

end CryptixTest.CertiAkita

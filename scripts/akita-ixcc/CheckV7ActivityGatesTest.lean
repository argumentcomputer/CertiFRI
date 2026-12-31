import CheckV7ActivityGates
import CheckV7KeyTest
import Lean

/-!
# CPU controls for the transparent v7 activity prefix

The CPU controls cover the physical prefix and transparent header.
They use no STARK body and make no claim of proof acceptance. The full-body theorem
uses the original Ix decoder to obtain canonical optional flags.
-/

namespace Ix.Cert.Akita.Binding.V7Raw.ActivityGatesTest

open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3.Wire (encU64)
open ActivityGates

private def required (i : ℕ) := i == 0 || i == 3

private def accepts (raw : ByteArray) : Bool :=
  (gates (channels 5 required raw)).all (· == 0)

private def check : IO Unit := do
  let raw := ByteArray.mk (encU64 1 ++ encU64 5 ++ [1,0,1,1,0]).toArray
  unless V7Guard.count raw && V7Guard.mask 5 required raw && accepts raw &&
      accepts (raw.push 255) && (gates (channels 5 required raw)).length == 27 do
    throw (IO.userError "single-header activity prefix")
  for i in [0:16] do
    if accepts (raw.set! i (raw[i]! ^^^ 1)) then
      throw (IO.userError s!"length byte {i} ignored")
  for i in [0:5] do
    let flipped := raw.set! (16+i) (raw[16+i]! ^^^ 1)
    if accepts flipped == required i || accepts (raw.set! (16+i) 2) ||
        accepts (raw.set! (16+i) 255) then
      throw (IO.userError s!"wrong activity condition at {i}")
  for size in [0:raw.size] do
    if accepts (raw.extract 0 size) then
      throw (IO.userError s!"truncation accepted at {size}")
  for weak in [raw.set! 17 2,raw.extract 0 20] do
    unless V7Guard.mask 5 required weak && !accepts weak do
      throw (IO.userError "optional flag canonicality")
  let wide := ByteArray.mk (encU64 1 ++ encU64 256 ++ List.replicate 256 1).toArray
  let checkWide := fun b => (gates (channels 256 (fun _ => true) b)).all (· == 0)
  unless checkWide wide && !checkWide (wide.set! 9 0) && !checkWide (wide.set! 271 0) do
    throw (IO.userError "two-byte length or final required position")

open V7Envelope
open Ix.Cert.MultiStark Ix.Cert.MultiStark.V7PureVerifier
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiBlake2b (Digest64)

private def flip (b : ByteArray) (i : ℕ) := b.set! i (b.get! i ^^^ 1)

private def fixture (vk : ByteArray) : IO Unit := do
  let some k := decodeV7Key vk | throw (IO.userError "layout-8 decoder")
  let claims := encodeClaims #[Array.ofFn fun i : Fin 18 => Goldilocks.ofNat (i.val+1)]
  let some words := decodeClaims claims | throw (IO.userError "claims decoder")
  let some claim := Digest64.ofBytes? (v7ClaimDigest64 words)
    | throw (IO.userError "claim digest")
  let key := Cryptix.CertiBlake2b.P3Bridge.ofP3Digest k.vkDigest64
  let pins : Pins := ⟨Cryptix.B2M16.root vk,key⟩
  let fri := k.sys.fri
  let params : V7.V7Params := ⟨fri.logBlowup,fri.numQueries,fri.commitPowBits,
    fri.queryPowBits,fri.maxLogArity,fri.logFinalPolyLen,0⟩
  let checkHeader := fun b =>
    (HeaderGates.gates (HeaderGates.input k words b)).all (· == 0)
  let checkActivity := fun b => (gates (input k b)).all (· == 0)
  let mask := ByteArray.mk (encU64 1 ++ encU64 2 ++ [0,1]).toArray
  unless k.sys.circuits.size == 2 && V7Guard.eligible k.sys mask && checkActivity mask &&
      checkActivity (mask.set! 16 1) && !checkActivity (mask.set! 17 0) &&
      !checkActivity (mask.set! 16 2) do
    throw (IO.userError "two-circuit fixed activation")
  for fixed in [false,true] do
    let header : V7.V7Header := ⟨false,.fp5,params,fixed,0,key,claim⟩
    let .ok bs := header.encode | throw (IO.userError "Ix header encoder")
    let wires := HeaderGates.input k words bs
    unless bs.size == 141 && (V7.V7Header.decode bs).toOption == some header &&
        checkHeader bs && checkHeader (bs ++ mask) &&
        (HeaderGates.gates wires).length == 141 &&
        (HeaderGates.withPins pins claim wires).length == 269 &&
        (HeaderGates.withPins pins claim wires).all (· == 0) do
      throw (IO.userError "transparent header or digest pin")
    if (verifyV7EnvelopeBytes false vk claims bs).isOk then
      throw (IO.userError "missing raw body accepted")
    for i in [0:141] do
      let bad := if i == 11 then bs.set! i (bs.get! i ^^^ 2) else flip bs i
      if checkHeader bad then
        throw (IO.userError s!"header byte {i} unbound")
    for flag in [2,3,128,255] do
      if checkHeader (bs.set! 11 flag) then
        throw (IO.userError s!"reserved flag {flag}")
    for cut in [0,4,12,13,14,76,77,78,139,140] do
      if checkHeader (bs.extract 0 cut) then
        throw (IO.userError s!"short header at {cut}")
    let some changedKey := Digest64.ofBytes? (flip key.toBytes 63)
      | throw (IO.userError "mutated key encoding")
    let some changedClaim := Digest64.ofBytes? (flip claim.toBytes 0)
      | throw (IO.userError "mutated claim encoding")
    if (HeaderGates.withPins {pins with embedded := changedKey} claim wires).all (· == 0) ||
        (HeaderGates.withPins pins changedClaim wires).all (· == 0) then
      throw (IO.userError "changed external pin accepted")

run_cmd do
  check
  let vk := StarkKey.sampleValidV7FullVk
  fixture vk
  fixture (((vk.set! 70 4).set! 76 3).set! 78 136)
  fixture (StarkKey.sampleValidV7FullVk (numQueries := 257))

end Ix.Cert.Akita.Binding.V7Raw.ActivityGatesTest

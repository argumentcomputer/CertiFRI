import Cryptix.CertiAkita.WideFrame

/-!
Replay the Rust transparent AIR section and compare the derived
challenge and every column target with its independent export.
Both expected digests come from outside the replay directory.
-/

set_option autoImplicit false

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiAkita.WideAir

private def digest (path : String) : IO Digest64 := do
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 64 do throw (IO.userError "expected exactly 64 bytes")
  let some d := readDigest64At bytes 0 | throw (IO.userError "digest parse failed")
  return d

private def flipByte (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [dir, keyPath, claimPath] := args |
    throw (IO.userError "CheckAkitaWideAir RESULTS EXPECTED_AUTH EXPECTED_CLAIM_DIGEST")
  let x : Public := ⟨← digest keyPath, ← digest claimPath⟩
  let root ← digest (dir ++ "/root.bin")
  let ctx ← IO.FS.readBinFile (dir ++ "/context.bin")
  let air ← IO.FS.readBinFile (dir ++ "/air.bin")
  let pcs ← IO.FS.readBinFile (dir ++ "/pcs.bin")
  let expected ← IO.FS.readBinFile (dir ++ "/opening.bin")
  let some s := shape? x ctx | throw (IO.userError "wrong shape, pinned ROM or public statement")
  let req := requestWith blake2bWhirOracle x
  let t ← IO.monoMsNow
  let some result := prepareWith blake2bWhirOracle x ctx pcs air |
    throw (IO.userError "PCS frame or AIR section rejected")
  let o := result.air
  let elapsed := (← IO.monoMsNow) - t
  unless result.pcs.root == root && result.pcs.group.size == 16 do
    throw (IO.userError "commitment digest or width differs")
  let some point := result.pcs.point? | throw (IO.userError "challenge draw exhausted")
  let coords := point.foldl (fun b x => b ++ Cryptix.CertiAkita.Fp128.le 16 x.val) ByteArray.empty
  let expectedPcs := coords ++ result.pcs.session.toBytes ++ Cryptix.CertiAkita.Fp128.le 16 result.pcs.value.val
  unless expectedPcs == (← IO.FS.readBinFile (dir ++ "/request.bin")) do
    throw (IO.userError "PCS point, opening session or value differs")
  IO.println s!"PCS root matched nv={result.pcs.nv}, point={point.size}, group={result.pcs.group.size}, proof={result.pcs.proof.size} bytes"
  unless encode o == expected do throw (IO.userError "opening coordinates or targets differ")
  IO.println s!"AIR {air.size} bytes, m={s.logN}, point={o.zWhir.size}, targets={o.targets.size}, replay={elapsed} ms"
  let wrong := { root with w0 := root.w0 ^^^ 1 }
  for offset in [0,16,80,144,208,216,224,232,240,248,256] do
    if (req (flipByte ctx offset) root air).isSome then
      throw (IO.userError s!"changed context accepted at byte {offset}")
  for bytes in [flipByte air 0, flipByte air 4, flipByte air (air.size/2), flipByte air (air.size-1),
      air.push 0, air.extract 0 (air.size-1)] do
    if (req ctx root bytes).isSome then throw (IO.userError "changed AIR section accepted")
  if (req ctx wrong air).isSome then throw (IO.userError "wrong independent root accepted")
  for offset in [0,8,9,17,49,81,85,299,300,555,572] do
    if (prepareWith blake2bWhirOracle x ctx (flipByte pcs offset) air).isSome then
      throw (IO.userError s!"changed commitment header accepted at byte {offset}")
  for offset in [300,540,556] do
    let bad := pcs.extract 0 offset ++ Cryptix.CertiAkita.Fp128.le 16 Cryptix.CertiAkita.Fp128.q ++
      pcs.extract (offset+16) pcs.size
    if (readFrame? s ctx bad).isSome then throw (IO.userError "noncanonical scalar accepted")
  if (readFrame? s ctx (pcs.push 0)).isSome then throw (IO.userError "overlong PCS accepted")
  IO.println "wrong key, claim, ROM, dimensions, commitment, AIR, profile and trailing bytes rejected"
  IO.println "PCS opening and packed-column correspondence remain separate obligations"

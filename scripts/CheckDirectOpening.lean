import Cryptix.CertiAkita.DirectTraceLine

/-!
# Full-width direct PCS fixture replay

Reconstruct the public bindings, sparse test polynomial, session, request and
entire signed challenge bank. The F and H images are supplied inputs to this
test. No arithmetic proof or terminal opening is accepted here.
-/

set_option autoImplicit false
open Cryptix.CertiAkita Cryptix.CertiAkita.Direct
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (p F E)

private def casesV1 : List (String × Profile × Nat) := [
  ("base-a",.a26,28672),
  ("arithmetic-a",.a27,28736),
  ("containers-a",.a27,28736),
  ("base-c",.c30,34688),
  ("leaf-a",.a26,28672),
  ("leaf-c",.c30,34688)]

private def fixtureKey : Profile → String
  | .c30 => "25061fbadd208cde64a0ed9ee81698f2a80986672179f8800134775e144c7a753d56290697b4a8c0be231de05c7c43bab675e589fc1f5af81b2ecdf015503bb1"
  | _ => "e209df0207e6dae90404d94889a26f2e2ce937fd8f5b515f45214614d760b085d6b753b9b619e85b139d9ca5c0001dd27b1dea24b2a835a4391868164eeffe2d"

private def atIndex (xs : List E) (i : Nat) : E :=
  xs.zipIdx.foldl (fun z x => z * if i.testBit x.2 then x.1 else 1 - x.1) 1

private def value (pt : List E) (n : Nat) : E :=
  [(0,1),(3,p-1),(1023,2^123),(1024,p/2),(n-1,p-2)].foldl
    (fun y t => y + atIndex pt t.1 * QuadField.embed (Fin.ofNat p t.2)) 0

private def liveV1 : String → Nat
  | "base-a" => 122803712
  | "arithmetic-a" => 133250048
  | "containers-a" => 185680384
  | "base-c" => 950237184
  | "leaf-a" => 120556032
  | "leaf-c" => 922058240
  | _ => 0

private def flipAt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

private def checkLine (dir : System.FilePath) (a : Profile) (prev : Reduction.Pending) : IO Unit := do
  let raw ← IO.FS.readBinFile (dir / "line.bin")
  let some q := TraceLine.replay? a prev raw | throw (IO.userError "trace switch")
  unless q.bytes == (← IO.FS.readBinFile (dir / "trace.bin")) do
    throw (IO.userError "wrong packed claim")
  let rejects := fun p bs => (TraceLine.replay? a p bs).isNone
  let some d := Digest64.ofBytes? (flipAt prev.session.toBytes 63) | throw (IO.userError "session")
  unless rejects prev (raw.push 0) && rejects prev (raw.extract 0 (raw.size-1)) &&
      rejects prev (flipAt raw 0) && rejects prev (flipAt raw 32) &&
      rejects prev (flipAt raw (raw.size-1)) && rejects {prev with session := d} raw &&
      rejects {prev with value := prev.value+1} raw &&
      rejects prev (Fp128.le 16 p ++ raw.extract 16 raw.size) do
    throw (IO.userError "trace mutation or invalid length")
  IO.println s!"line={raw.size} coordinates={q.point.length} packed claim pending"

private def checkHandoff (source dir : System.FilePath) (profile : Profile) (live arith : Nat) :
    IO Unit := do
  let read := fun name => IO.FS.readBinFile (source / name)
  let actual := fun name => IO.FS.readBinFile (dir / name)
  let some key := Digest64.ofHex? (fixtureKey profile) | throw (IO.userError "VK label")
  let stmt ← read "statement"
  let some b := leaf? key.toBytes (← read "statement.digest64") stmt (← read "claims") |
    throw (IO.userError "statement binding")
  let context ← read "context"
  let heights ← read "heights"
  unless context == (← actual "context") && heights == (← actual "heights") &&
      profile.heights == heights.size && stmt == (← actual "statement") &&
      key.toBytes == (← read "vk_auth.digest64") && b.claims.toBytes == (← read "claim.digest64") do
    throw (IO.userError "handoff binding mismatch")
  let x : Input := ⟨profile,b,live,arith,context⟩
  let raw ← actual "arithmetic"
  unless raw.size == arith && x.preamble == (← actual "prefix") do
    throw (IO.userError "profile or arithmetic size")
  let some scalars := readPoints raw (arith/32) 0 | throw (IO.userError "arithmetic scalar")
  unless points scalars == raw do throw (IO.userError "arithmetic framing")
  let cm ← actual "cm"
  let some f := readImage? cm | throw (IO.userError "F")
  let some h := readImage? (← actual "opening") | throw (IO.userError "H")
  let some q := readV1? x cm (← actual "request") | throw (IO.userError "handoff request")
  unless (readV1? x cm (← read "request")).isNone && q.root.toBytes == (← actual "root") &&
      (seed x q h).toBytes == (← actual "fold-seed") do
    throw (IO.userError "seed or root")
  let subtotal := heights.size + arith + 256 + Reduction.proofBytes profile
  IO.println s!"native handoff nv={profile.nv} live={live} arithmetic={raw.size} subtotal={subtotal}"
  if ← (dir / "reduction.bin").pathExists then
    let proof ← actual "reduction.bin"
    let some p := Reduction.replay? x f q proof | throw (IO.userError "handoff reduction")
    unless proof.extract 0 256 == QuadProduct.encodeRow h && p.bytes == (← actual "pending.bin") do
      throw (IO.userError "pending opening differs")
    IO.println s!"reduction={proof.size} pending={p.point.length} variables"
    if ← (dir / "fold2.bin").pathExists then
      let proof2 ← actual "fold2.bin"
      let some r := Second.replay? profile p proof2 | throw (IO.userError "second handoff")
      unless r.bytes == (← actual "pending2.bin") do throw (IO.userError "second opening differs")
      IO.println s!"second={proof2.size} pending={r.point.length} variables"
      if ← (dir / "line.bin").pathExists then checkLine dir profile r

private def testCase (source dir : System.FilePath) (a : Profile) (arith : Nat) (reduce : Bool) : IO Unit := do
  let read := fun name => IO.FS.readBinFile (source / name)
  let kat := fun name => IO.FS.readBinFile (dir / name)
  let some vk := Digest64.ofHex? (fixtureKey a) | throw (IO.userError "VK label")
  let stmt ← read "statement"
  let expected ← read "statement.digest64"
  let claims ← read "claims"
  let some b := leaf? vk.toBytes expected stmt claims | throw (IO.userError "statement or row")
  unless b.claims.toBytes == (← read "claim.digest64") && b.vkAuth.toBytes == (← read "vk_auth.digest64") do
    throw (IO.userError "VK or claim digest")
  let heights ← read "heights"
  unless heights.size == a.heights && 2*(← read "arithmetic").size == arith do
    throw (IO.userError "wrong fixture profile")
  let n := a.width*1024+3
  let x : Input := ⟨a,b,n,arith,"Ix.Akita.Direct.TestV1".toUTF8 ++ heights⟩
  let cm ← kat "cm.bin"
  let some f := readImage? cm | throw (IO.userError "F row")
  let some h := readImage? (← kat "opening.bin") | throw (IO.userError "H row")
  let d := root x f
  unless x.context == (← kat "context.bin") && d.toBytes == (← kat "root.bin") do
    throw (IO.userError "context or root")
  let pt := (List.range a.nv).map fun i => (⟨Fin.ofNat p (i+3),7⟩ : E)
  let session := hashWithPersonal "IX.Akita.KAT0001".toUTF8 d.toBytes
  let q : OpeningRequestV1 := ⟨d,pt,session,value pt n⟩
  let raw ← kat "v1.bin"
  unless q.bytes x == raw ∧ readV1? x cm raw = some q do
    throw (IO.userError "request or low-axis-first MLE")
  let sd := seed x q h
  unless sd.toBytes == (← kat "fold-seed.bin") do throw (IO.userError "seed")
  let bank ← kat "lanes.bin"
  unless bank.size == a.width*256 do throw (IO.userError "lane length")
  for i in [:a.width] do
    let bytes := (lane sd i).toArray
    let buf : ByteArray := ⟨bytes.map fun s => if s = 1 then 1 else if s = -1 then 255 else 0⟩
    unless bank.extract (i*256) (i*256+256) == buf do throw (IO.userError s!"lane {i}")
  let rejects := fun t => (readV1? x cm t).isNone
  unless rejects (← read "request") && rejects (raw.push 0) && rejects (raw.extract 0 (raw.size-1)) do
    throw (IO.userError "field-1 or length control")
  for i in [8,16,17,18,19,20,24,28,36,40,103,104,167,168,231,232,295] do
    unless rejects (flipAt raw i) do throw (IO.userError s!"changed public byte {i}")
  for i in [:16] do
    for j in [0,4] do
      unless (leaf? vk.toBytes expected stmt (flipAt claims (32+8*i+j))).isNone do
        throw (IO.userError s!"claim word {i}")
  for i in [296,312,raw.size-32,raw.size-16] do
    unless rejects (raw.extract 0 i ++ Fp128.le 16 p ++ raw.extract (i+16) raw.size) do
      throw (IO.userError "noncanonical field word")
  for i in [296,312,raw.size-96,raw.size-33,raw.size-32,raw.size-16] do
    let some alt := readV1? x cm (flipAt raw i) | throw (IO.userError "expected canonical alternative")
    unless seed x alt h != sd do throw (IO.userError "body binding")
  if reduce then
    let proof ← kat "reduction.bin"
    let some pending := Reduction.replay? x f q proof | throw (IO.userError "direct reduction failed")
    unless pending.bytes == (← kat "pending.bin") do throw (IO.userError "wrong pending evaluation")
    let bad := fun bytes => (Reduction.replay? x f q bytes).isNone
    unless bad (proof.push 0) && bad (proof.extract 0 (proof.size-1)) &&
        bad (flipAt proof 0) && bad (flipAt proof 256) && bad (flipAt proof 520) &&
        bad (flipAt proof (256+Reduction.headerBytes a)) do
      throw (IO.userError "invalid proof prefix accepted")
    IO.println s!"reduction={proof.size} pending={pending.point.length} coordinates"
    if ← (dir / "fold2.bin").pathExists then
      let proof2 ← kat "fold2.bin"
      let some p := Second.replay? a pending proof2 | throw (IO.userError "second reduction failed")
      unless p.bytes == (← kat "pending2.bin") do throw (IO.userError "second pending evaluation")
      let rejects2 := fun prev bytes => (Second.replay? a prev bytes).isNone
      let some d := Digest64.ofBytes? (flipAt pending.session.toBytes 63) | throw (IO.userError "session")
      unless rejects2 pending (proof2.push 0) && rejects2 pending (proof2.extract 0 (proof2.size-1)) &&
          rejects2 pending (flipAt proof2 0) && rejects2 pending (flipAt proof2 256) &&
          rejects2 pending (flipAt proof2 520) && rejects2 {pending with session := d} proof2 &&
          rejects2 pending (flipAt proof2 (256+Second.headerBytes a)) do
        throw (IO.userError "second reduction mutation")
      IO.println s!"second={proof2.size} pending={p.point.length} coordinates"
      if ← (dir / "line.bin").pathExists then checkLine dir a p
  IO.println s!"nv={a.nv} bytes={raw.size} lanes={a.width} OK"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let a::b::tail := args | throw (IO.userError "CheckDirectOpening SESSION-A OUTPUT [--reduce CASE]")
  match tail with
  | [] =>
    for (name,profile,arith) in casesV1 do
      IO.println s!"fixture {name}"
      testCase (System.FilePath.mk a / "v1" / name) (System.FilePath.mk b / name) profile arith false
  | ["--handoff",name] =>
    let some (_,profile,arith) := casesV1.find? (·.1 == name) | throw (IO.userError "unknown case")
    checkHandoff (System.FilePath.mk a / "v1" / name) (System.FilePath.mk b / name)
      profile (liveV1 name) arith
  | ["--reduce",name] =>
    let some (_,profile,arith) := casesV1.find? (·.1 == name) | throw (IO.userError "unknown case")
    testCase (System.FilePath.mk a / "v1" / name) (System.FilePath.mk b / name) profile arith true
  | _ => throw (IO.userError "expected --handoff or --reduce and case name")

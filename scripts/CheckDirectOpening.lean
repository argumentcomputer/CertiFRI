import Cryptix.CertiAkita.DirectTailReader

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

private def fixturePins (a : Profile) (vk : Digest64) : Option Native.Pins := do
  let (program,key) := match a with
    | .c30 => ("4449570bc57311b3a22052d23e58a6d11ba4c9277cfffb74393ebe9668dce98bac6a8cadabe786043527fad5e8dbcfea0dbd1e993f8c22acbf2971bbc0f5a745",
        "02bc426305cc9f7acb8496087c8b0a59bc3aca92be9c57674012f73700154c0da5e0f478d5dbdf56ff682240097ed2d78b69e725e484e216956107c934a335cd")
    | _ => ("08bea4a6dcd6fcf7cdb06bf64b3c66c8d7e1b1640af12a618614d4f8f267cb05183b9fa3bc76a224e655ef827aac6fa3c4a92239dfe1858a24d39b83ef70683e",
        "0f9af98315fda1179b18f997ddd4d56cba9947b2798212e68c2b7cde2c9b23ea33776c75283f27a452576e7ae439a32ad9af6bb083b12a57b0f8a460c824efea")
  return ⟨a,vk,← Digest64.ofHex? program,← Digest64.ofHex? key⟩

private def fixtureLayout : Nat → Option Native.Layout
  | 122803712 => some ⟨122803712,65403392,79692288⟩
  | 133250048 => some ⟨133250048,71552000,86466048⟩
  | 185680384 => some ⟨185680384,93270016,125912064⟩
  | 950237184 => some ⟨950237184,601826816,558874624⟩
  | 120556032 => some ⟨120556032,63767552,78384640⟩
  | 922058240 => some ⟨922058240,574578688,548123136⟩
  | _ => none

private def flipAt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

private def checkTail (dir : System.FilePath) (a : Profile) (c : TraceLine.Claim) : IO Unit := do
  let raw ← IO.FS.readBinFile (dir / "tail.bin")
  let some out := Tail.replay? a c raw | throw (IO.userError "packed tail")
  unless out.bytes == (← IO.FS.readBinFile (dir / "pending3.bin")) &&
      out.point.length == Tail.variables a do throw (IO.userError "wrong packed tail endpoint")
  let some setup := QuadSetup.derive? a.capacity | throw (IO.userError "tail setup")
  let run := fun v (bs : ByteArray) => do
    let h ← Tail.header? a v (bs.extract 0 Tail.headerBytes)
    Tail.run? h setup bs
  let rejects := fun v bs => (run v bs).isNone
  let some d := Digest64.ofBytes? (flipAt c.session.toBytes 63) | throw (IO.userError "tail session")
  unless rejects c (raw.push 0) && rejects c (raw.extract 0 (raw.size-1)) &&
      rejects {c with session := d} raw && rejects {c with value := c.value+1} raw &&
      rejects {c with sel := ⟨0,0⟩} raw && rejects {c with point := c.point.drop 1} raw &&
      rejects c (raw.extract 0 8 ++ Fp128.le 16 p ++ raw.extract 24 raw.size) &&
      rejects c (raw.extract 0 264 ++ Fp128.le 16 p ++ raw.extract 280 raw.size) &&
      rejects c (raw.extract 0 520 ++ Fp128.le 8 (Tail.maxEnergy a+1) ++ raw.extract 528 raw.size) do
    throw (IO.userError "packed tail header mutation")
  for i in [0,8,263,264,519,520,527,528,532,564,596,raw.size-33,raw.size-32,raw.size-1] do
    unless rejects c (flipAt raw i) do throw (IO.userError s!"accepted damaged tail at {i}")
  IO.println s!"tail={raw.size} active={Tail.active a} pending={out.point.length} terminal required"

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
  if ← (dir / "tail.bin").pathExists then
    checkTail dir a q
  else
    IO.println s!"line={raw.size} coordinates={q.point.length} packed claim pending"

private def checkHandoff (source dir : System.FilePath) (profile : Profile) (live arith : Nat)
    (wide : Bool) :
    IO Unit := do
  let read := fun name => IO.FS.readBinFile (source / name)
  let actual := fun name => IO.FS.readBinFile (dir / name)
  let some key := Digest64.ofHex? (fixtureKey profile) | throw (IO.userError "VK label")
  let stmt ← read "statement"
  let some b := leaf? key.toBytes (← read "statement.digest64") stmt (← read "claims") |
    throw (IO.userError "statement binding")
  unless (← (dir / "tail.bin").pathExists) == (← (dir / "pending3.bin").pathExists) do
    throw (IO.userError "incomplete tail handoff")
  let oldContext ← read "context"
  let heights ← read "heights"
  let x : Input ← if wide then do
    let some pins := fixturePins profile key | throw (IO.userError "package pins")
    let some layout := fixtureLayout live | throw (IO.userError "layout")
    let some input := Native.input? pins layout heights (← read "statement.digest64") stmt
        (← read "claims") | throw (IO.userError "native role")
    unless input.context.size == oldContext.size+32 && input.arithmeticSize == arith &&
        input.context.extract 52 116 == pins.packageId.toBytes &&
        input.context.extract 124 188 == pins.standalone.toBytes do
      throw (IO.userError "full-width context")
    for f in ["reduction.bin","fold2.bin","line.bin","pending.bin","pending2.bin","trace.bin"] do
      unless ← (dir / f).pathExists do throw (IO.userError s!"missing native {f}")
    pure input
  else pure ⟨profile,b,live,arith,oldContext⟩
  unless x.context == (← actual "context") && heights == (← actual "heights") &&
      profile.heights == heights.size && stmt == (← actual "statement") &&
      key.toBytes == (← read "vk_auth.digest64") && b.claims.toBytes == (← read "claim.digest64") do
    throw (IO.userError "handoff binding mismatch")
  let raw ← actual "arithmetic"
  unless raw.size == arith && x.preamble == (← actual "prefix") do
    throw (IO.userError "profile or arithmetic size")
  let some scalars := readPoints raw (arith/32) 0 | throw (IO.userError "arithmetic scalar")
  unless points scalars == raw do throw (IO.userError "arithmetic framing")
  let cm ← actual "cm"
  let some f := readImage? cm | throw (IO.userError "F")
  let some h := readImage? (← actual "opening") | throw (IO.userError "H")
  let request ← actual "request"
  let some q := readV1? x cm request | throw (IO.userError "handoff request")
  if wide then
    unless (readV1? {x with context := oldContext} cm request).isNone do
      throw (IO.userError "accepted legacy package context")
    for off in [52,83,84,115,124,155,156,187,x.context.size-1] do
      unless (readV1? {x with context := flipAt x.context off} cm request).isNone do
        throw (IO.userError s!"accepted changed context at {off}")
    IO.println s!"full-width package context={x.context.size} B"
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
  let a::b::tail := args | throw (IO.userError "CheckDirectOpening SESSION-A OUTPUT [--tail CASE]")
  match tail with
  | [] =>
    for (name,profile,arith) in casesV1 do
      IO.println s!"fixture {name}"
      testCase (System.FilePath.mk a / "v1" / name) (System.FilePath.mk b / name) profile arith false
  | ["--handoff",name] =>
    let some (_,profile,arith) := casesV1.find? (·.1 == name) | throw (IO.userError "unknown case")
    checkHandoff (System.FilePath.mk a / "v1" / name) (System.FilePath.mk b / name)
      profile (liveV1 name) arith false
  | ["--handoff-b2",name] =>
    let some (_,profile,arith) := casesV1.find? (·.1 == name) | throw (IO.userError "unknown case")
    checkHandoff (System.FilePath.mk a / "v1" / name) (System.FilePath.mk b / name)
      profile (liveV1 name) arith true
  | ["--tail",name] =>
    let some (_,profile,arith) := casesV1.find? (·.1 == name) | throw (IO.userError "unknown case")
    let dir := System.FilePath.mk b / name
    for file in ["reduction.bin","fold2.bin","line.bin","tail.bin","pending3.bin"] do
      unless ← (dir / file).pathExists do throw (IO.userError s!"missing {file}")
    testCase (System.FilePath.mk a / "v1" / name) dir profile arith true
  | ["--reduce",name] =>
    let some (_,profile,arith) := casesV1.find? (·.1 == name) | throw (IO.userError "unknown case")
    testCase (System.FilePath.mk a / "v1" / name) (System.FilePath.mk b / name) profile arith true
  | _ => throw (IO.userError "expected --handoff-b2, --handoff, --tail or --reduce and case name")

import Cryptix.CertiAkita.FirstFoldCanonical
import Lean

/-!
# AFQ1 wire and transcript checks

The constants are independent known answers from the integer reference.
A successful parse promises canonical encoding and bounded responses.
The native integration test checks the separate matrix equations.
-/

namespace CryptixTest.CertiAkita.FoldCases

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir

def flip (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def patch (b : ByteArray) (i : Nat) (part : ByteArray) :=
  b.extract 0 i ++ part ++ b.extract (i + part.size) b.size

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Replace exactly one 19-bit code, preserving the five bits belonging
to the following coefficient. The index points to the column tag. -/
def digit (b : ByteArray) (i n : Nat) :=
  patch b (i+1) ⟨#[n.toUInt8,(n/256).toUInt8,(b[i+3]! &&& 0xf8) ||| (n/65536).toUInt8]⟩

def responseShape (z : QuadraticResponse.Response) : Bool :=
  (List.range 52).filter (fun j => !QuadraticResponse.empty z.toArray[j]!) ==
    [0,1,13,14,26,27,39,40] && QuadraticResponse.check z &&
    (QuadraticResponse.sparseEncode z).size == 9780

private def reject (label : String) (b : ByteArray) : IO Unit := do
  if FirstFold.admitted b && (FirstFold.decode? (FirstFold.opening b)).isSome then
    throw (IO.userError s!"AFQ1 accepted {label}")

/-- The all-zero response has a 52-byte encoding. This keeps both
dense controls below the frame cap and isolates the D encoding rule. -/
private def dense (b : ByteArray) (o : FirstFold.Opening) : IO Unit := do
  let start := b.extract 0 77392 ++ FirstFold.tag false
  let body := FirstFold.words o.partials
  let tail := zeros 52
  let redundant := start ++ body ++ tail
  unless redundant.size == 93829 && FirstFold.admitted redundant do
    throw (IO.userError "AFQ1 dense control exceeds the wire budget")
  reject "redundant dense D" redundant
  let changed := start ++ flip body 32 ++ tail
  let some alt := FirstFold.decode? (FirstFold.opening changed)
    | throw (IO.userError "AFQ1 rejected nonconstant dense D")
  unless !FirstFold.compact alt.partials && QuadraticResponse.active alt.z == 0 &&
      FirstFold.frame (FirstFold.air changed) alt == changed do
    throw (IO.userError "AFQ1 dense re-encoding")

private def endpoints (b : ByteArray) : IO Unit := do
  for code in [0,2*QuadraticResponse.cap] do
    let packet := digit b 77649 code
    let some o := FirstFold.decode? (FirstFold.opening packet)
      | throw (IO.userError s!"AFQ1 rejected valid endpoint {code}")
    let expected := if code == 0 then q - QuadraticResponse.cap else QuadraticResponse.cap
    unless ((o.z.get 0).get 0).val == expected &&
        FirstFold.frame (FirstFold.air packet) o == packet do
      throw (IO.userError "AFQ1 decoded a wrong endpoint")
  reject "first code above cap" (digit b 77649 (2*QuadraticResponse.cap+1))
  reject "maximal 19-bit code" (digit b 77649 (2^19-1))

def columns (x : QuadraticResponse.Column) (n : Nat) : QuadraticResponse.Response :=
  Vector.ofFn fun i => if i.val < n then x else QuadraticResponse.zero

/-- Only the frame cap distinguishes these two otherwise canonical
openings. The matrix equations are outside this parser test. -/
private def sizeLimit (work : ByteArray) (o : FirstFold.Opening) : IO Unit := do
  let packet := fun n => FirstFold.frame work {o with z := columns (o.z.get 0) n}
  let fits := packet 18
  let over := packet 19
  unless fits.size == 99589 && over.size == 100805 &&
      FirstFold.admitted fits && !FirstFold.admitted over &&
      (FirstFold.decode? (FirstFold.opening fits)).isSome &&
      (FirstFold.decode? (FirstFold.opening over)).isSome do
    throw (IO.userError "AFQ1 canonical frame budget")

private def first (b work old : ByteArray) : IO Unit := do
  unless b.size == 87429 && b.extract 0 4 == "AFQ1".toUTF8 && FirstFold.admitted b &&
      FirstFold.air b == work && b[77392]? == some 1 && b[77649]? == some 1 &&
      Cryptix.Sha3.sha3_256 b ==
        le 32 0x55f1a25c8f95012d7094457071550842a3f598ada368e51ddcabb74ae7ad9fca do
    throw (IO.userError "AFQ1 fixture, work prefix or offsets changed")
  let some o := FirstFold.decode? (FirstFold.opening b)
    | throw (IO.userError "AFQ1 opening parse")
  unless FirstFold.frame work o == b && FirstFold.compact o.partials &&
      FirstFold.words (FirstFold.heads o.partials) == b.extract 77393 77649 &&
      FirstFold.images o.inputs == b.extract 11856 77392 && responseShape o.z do
    throw (IO.userError "AFQ1 noncanonical opening")
  let some r := Work.request? 9 Example.context Example.commitment work
    | throw (IO.userError "AFQ1 strict AIR request")
  let some p := QuadraticRoot.Point.ofCoords? r.point
    | throw (IO.userError "AFQ1 point length")
  let cs := FirstFold.draws FirstFold.blake Example.commitment r p o.msg
  unless r.value == ⟨25288954871643181942588959475210621794,264308927198347015163257022580274371948⟩ &&
      QuadraticRoot.scalar p (QuadraticRoot.digits o.partials) == r.value &&
      Sparse.encodeCandidate (cs.get 0) == 0x2ac1ad3c4dc6d59e62ec74a513dee8da &&
      Sparse.encodeCandidate (cs.get 7) == 0xdda0a8ee3dd5a1e1b0d7cf0ede025f39 do
    throw (IO.userError "AFQ1 scalar or challenge mismatch")
  for pre in [Disclosure.prefixBytes old,flip work 8832,flip work 11336] do
    if (Work.request? 9 Example.context Example.commitment pre).isSome then
      throw (IO.userError "AFQ1 accepted wrong AIR profile or work nonce")
  reject "previous disclosure" old
  reject "wrong header" (flip b 0)
  reject "truncated opening" (b.extract 0 11855)
  reject "truncated D" (b.extract 0 77648)
  reject "truncated response body" (b.extract 0 (77649 + QuadraticResponse.columnSize))
  reject "missing final tag" (b.extract 0 (b.size-1))
  reject "trailing byte" (b.push 0)
  if FirstFold.admitted (b ++ zeros (100000-b.size)) then
    throw (IO.userError "AFQ1 failed strict frame cap")
  for i in [11344,11360,11856,11872,77393,77409] do
    reject s!"noncanonical scalar at {i}" (patch b i (le 16 q))
  reject "unknown D tag" (b.set! 77392 2)
  reject "wrong D width" (b.set! 77392 0)
  reject "unknown response tag" (b.set! 77649 2)
  reject "invalid trailing tag" (b.set! (b.size-1) 255)
  reject "explicit zero body" (patch b 77650 (QuadraticResponse.columnBytes QuadraticResponse.zero))
  endpoints b
  dense b o
  sizeLimit work o

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  first (← IO.FS.readBinFile (dir / "vectors" / "first_fold.bin"))
    (← IO.FS.readBinFile (dir / "vectors" / "air_work.bin"))
    (← IO.FS.readBinFile (dir / "vectors" / "air_public.bin"))

end CryptixTest.CertiAkita.FoldCases

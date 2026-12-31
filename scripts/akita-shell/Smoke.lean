import Cryptix.CertiAkita.ShellBindDigits

/-!
# Native signed-shell regression checks

Run `scripts/check-akita-shell.sh` for all profiles and two small
end-to-end extractions. Add `--full` to run the remaining coordinate
inverses as well. The synthetic matrices have two rows, three columns
and two input blocks. This test does not exercise the APQ2 wire.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

namespace AkitaShellSmoke

private def expect (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"signed shell check failed at {label}")

private def seedDigest : Digest64 :=
  ⟨0x0123456789abcdef,0xfedcba9876543210,0x13579bdf2468ace0,0x1122334455667788,
    0xbeef,0,0,0⟩

private def ignored (p : Profile) : Digest64 :=
  {seedDigest with w4 := seedDigest.w4 ^^^ (1 <<< p.high.toUInt64), w5 := 1, w6 := 2, w7 := 3}

/-- Independent colex vectors generated with Python math.comb and
hashlib.blake2b. Scan down from d−1, including position j when the
remaining rank is at least choose(j,remaining weight). Apply sign
bits in increasing position order. Hash bytes ff, 00, 01 for −1, 0, 1. -/
private def expectedHash : Profile → String
  | .d256 => "bd79c17a74e633517759f1e693b2b2f55e7f0aebc4e2783ef710da9885b33857" ++
      "8ca28ffb6437692b401cdd5431e00e6a0b71cc1c2651a622c5629b3b193f6984"
  | .d512 => "0e532d9339bf4c0bb7453ce650af1addbe065e640da17066810886ed6f5a9bda" ++
      "b60389565d658012995894d299a129c25e6d7032b83090fa1af5def7e029719b"
  | .d1024 => "69bab44dd3e314450ed0a4f32d47c7d7e89cc306a8c7767ffef75aa9011425cc" ++
      "d3ad4a2f8d1b73762f20c0eacb88499bc237c163fef74fcb430c7af8f0c0ea28"
  | .d2048 => "2d269089ba58516b171289f24866f899ce7efedbe05b6e895c62fd5728e77fc8" ++
      "d92187053d8de899f8001816093d6ccd279dab41d22f04989404358701e8b547"

private def sampler (p : Profile) : IO Unit := do
  let raw := 0xbeef112233445566778813579bdf2468ace0fedcba98765432100123456789abcdef
  let v := draw p seedDigest
  let last := {seedDigest with w4 := seedDigest.w4 ^^^ (1 <<< (p.high-1).toUInt64)}
  expect "little-endian slot" ((slot p seedDigest).val == raw % 2^p.k)
  expect "signed support" (v.toList.all allowed && (v.toList.filter Sparse.isUnit).length == p.w)
  expect "slot round trip" (UnitShell.encode p.w v == (slot p seedDigest).val)
  expect "last observed bit" (slot p last != slot p seedDigest && draw p last != v)
  expect "first ignored bit and unused limbs" (ignored p != seedDigest &&
    slot p (ignored p) == slot p seedDigest && draw p (ignored p) == v)
  let bytes : ByteArray := ⟨v.toArray.map fun a => if a == -1 then 255 else a.val.toUInt8⟩
  expect "independent shell vector" ((Cryptix.CertiBlake2b.hash bytes).toHex == expectedHash p)

private def powers (p : Profile) (sq mul : Nat) : IO Unit := do
  let x := Vector.ofFn (Poly.mono (p.d-1) 1 : Poly q p.d)
  let one := Vector.ofFn (Poly.one : Poly q p.d)
  expect "inverse schedule" (Power.bits p == sq+1 && Power.budget p == (sq,mul))
  expect "power zero" (Power.power x 0 == one)
  expect "power one" (Power.power x 1 == x)
  expect "negative wrap" (Power.power x 2 == Vector.ofFn (Poly.mono (p.d-2) (-1)))
  let five := Power.execute x 5
  expect "square and multiply" (five.value == Vector.ofFn (Poly.mono (p.d-5) 1) &&
    five.squares == 2 && five.multiplies == 1)

private def digits : IO Unit := do
  let bytes := seedDigest.toBytes
  expect "digest length" (Digest64.ofBytes? bytes == some seedDigest &&
    (Digest64.ofBytes? (bytes.extract 0 63)).isNone && (Digest64.ofBytes? (bytes.push 0)).isNone)
  let x : Bind.Packed 4 2 := #v[#v[0,1,512,-1],#v[44,65537,-512,Fin.ofNat q (q/2)]]
  let a := Bind.encode 512 13 x
  let b := Bind.encode 4 43 x
  expect "radix 1024" (Bind.decode 512 13 a == x && Bind.recoded 512 13 a && Bind.fits 512 a)
  expect "radix 8" (Bind.decode 4 43 b == x && Bind.recoded 4 43 b && Bind.fits 4 b)
  let outside : Bind.Packed 4 (13*2) := Vector.replicate _ (Vector.replicate _ 512)
  expect "closed height vs half-open digits" (Bind.fits 512 outside && !(Bind.recoded 512 13 outside))
  let edge : Bind.Packed 3 1 := #v[#v[-512,0,512]]
  expect "height cutoff" (Bind.fits 512 edge && !(Bind.fits 511 edge))
  let w := Bind.difference edge (Bind.zeros 3 1)
  let zero : RingMatrix q 3 2 1 := fun _ _ _ => 0
  let last : RingMatrix q 3 2 1 := fun i _ => if i.val = 0 then fun _ => 0 else Poly.one
  expect "signed representatives" (w == #v[#v[-512,0,512]] && Bind.residues w == edge)
  expect "witness bounds" (Bind.validate zero 512 w && !(Bind.validate zero 511 w))
  expect "all matrix rows" (!(Bind.validate last 512 w))
  expect "zero reduction" (!(Bind.validate zero 512 (Bind.difference edge edge)) &&
    !(Bind.validate zero q (#v[#v[Int.ofNat q,0,0]] : Bind.Witness 3 1)))

private def bump {d n : Nat} (z : Bind.Packed d n) (row : Nat) : Bind.Packed d n :=
  Vector.ofFn fun i => Vector.ofFn fun k =>
    Recover.read z i k + if i.val = row && k.val = 0 then 1 else 0

private def rows (p : Profile) (h : Nat) (recover : Bool) : IO Unit := do
  let xs : Vector (Recover.Columns p h 3) 2 := Vector.ofFn fun i => Vector.ofFn fun j =>
    let power := if i.val = 1 && j.val = 0 then 0 else 1 + i.val*3 + j.val
    let value := if i.val = 1 && j.val = 0 then 1 else Fin.ofNat q (10+i.val+j.val)
    Vector.ofFn (Poly.mono power value)
  let A : RingMatrix q (h*p.d) 2 3 := fun i j =>
    if i.val = 0 then (if j.val = 0 then Poly.one else fun _ => 0)
    else Poly.mono (j.val+1) (Fin.ofNat q (3+j.val))
  -- Keep a full-rank colex sample in the common coordinate. In the
  -- selected coordinate, flip one sign at stride 1 and two at stride 2.
  -- The latter exercises a nonconstant inverse at dimension 256.
  let changed := {Digest64.zero with w0 := if h = 2 then 3 else 1}
  let ds : Recover.Digests 2 := #v[seedDigest,Digest64.zero]
  let es : Recover.Digests 2 := #v[ignored p,changed]
  let z := Recover.fold p h ds xs
  let w := Recover.fold p h es xs
  let images := Recover.publicImages A xs
  let cap := Bind.foldHeight p 2 512
  expect "only one sampled slot changes" (Recover.neighbors p 1 ds es && !(Recover.neighbors p 0 ds es))
  expect "duplicate slot" ((Recover.block? p h 0 ds #v[ignored p,Digest64.zero] z z).isNone)
  expect "two changed slots" ((Recover.block? p h 1 ds #v[changed,changed] z w).isNone)
  expect "honest packed rows" (Bind.boundedCheck p h cap A images ds z &&
    Bind.boundedCheck p h cap A images es w)
  expect "wrong coordinate" ((Recover.extract? p h A images 0 ds es z w).isNone)
  if h = 0 then
    expect "zero stride" ((Recover.extract? p h A images 1 ds es z w).isNone)
    return
  expect "wrong challenge" (!(Recover.check p h A images ds w))
  expect "insufficient height" (!(Bind.boundedCheck p h 0 A images ds z))
  let bad := images.set 1 (bump (images.get 1) 1)
  expect "tampered last public row" (!(Recover.check p h A bad ds z) &&
    (Recover.extract? p h A bad 1 ds es z w).isNone)
  expect "tampered second response" ((Recover.extract? p h A images 1 ds es z (bump w 0)).isNone)
  if recover then
    -- The selected block's first column is one. Its recovered value
    -- checks multiplication by the embedded inverse directly.
    let some y := Recover.extract? p h A images 1 ds es z w
      | throw (IO.userError "honest extraction failed")
    expect "all recovered coefficients" (y == xs.get 1 && Recover.image A y == images.get 1)

def run (full : Bool) : IO Unit := do
  digits
  let d := Power.delta .d256 Digest64.zero {Digest64.zero with w0 := 1}
  let inverse := Power.execute d (Power.exponent .d256)
  expect "full inverse" (Coordinate.product inverse.value d == Vector.ofFn Poly.one &&
    inverse.squares == 2047 && inverse.multiplies == 1087)
  rows .d256 0 false
  rows .d256 2 true
  IO.println "Signed digits, witness validation, inverse and stride controls passed."
  for (p,sq,mul) in [(Profile.d256,2047,1087),(.d512,4095,2077),
      (.d1024,8191,4151),(.d2048,16383,8288)] do
    sampler p
    powers p sq mul
    let recover := full || p == .d256
    rows p 1 recover
    IO.println s!"d={p.d} k={p.k} weight={p.w} height={Bind.foldHeight p 2 512} products={sq+mul} recovery={recover}"
    (← IO.getStdout).flush

end AkitaShellSmoke

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--full"] do
    throw (IO.userError "expected no arguments or --full")
  AkitaShellSmoke.run (!args.isEmpty)

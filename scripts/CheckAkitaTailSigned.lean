import CryptixProofs.CertiAkita.DirectTailSignRowsCheck
import CryptixProofs.CertiAkita.DirectTailSignRouter
import CryptixProofs.CertiAkita.DirectTailRouter

/-!
# CPU regression checks for signed packed-tail evidence

The expected geometry is fixed independently of the profile helpers.
Each shape is checked at its exact values and with each coordinate
changed by one. The row inputs are synthetic rejection controls.
-/

open Cryptix.CertiAkita
open Cryptix.CertiAkita.Direct
open Product.Physical
open QuadField (F)
open Tail.Sign (verifyRow verifyShape)

private def ensure (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"failed {name}")

private def checkFamily (a : Profile) (name : String) (d n b : Nat) : IO Unit := do
  ensure s!"{name} exact" (verifyShape a d n b)
  for near in [b-1,b+1] do
    ensure s!"{name} bound {near}" (!verifyShape a d n near)
  for near in [d-1,d+1] do
    ensure s!"{name} dimension {near}" (!verifyShape a near n b)
  for near in [n-1,n+1] do
    ensure s!"{name} column count {near}" (!verifyShape a d near b)

private def checkProfile (a : Profile) (name : String) (wide : Bool)
    (blocks padded height radius : Nat) : IO Unit := do
  ensure s!"{name} setup width" ((DigitCheck.shape .second a).wide == wide)
  ensure s!"{name} live count" (Tail.blocks a == blocks)
  ensure s!"{name} registry count" (ExtractRegistry.blocks (DigitCheck.shape .second a) == padded)
  ensure s!"{name} height" (Tail.height a == height)
  ensure s!"{name} energy radius" (Tail.Sign.R a == radius)
  checkFamily a s!"{name} image" 256 (128*blocks) (radius+8)
  checkFamily a s!"{name} image first bits" 32 1024 (radius+1)
  checkFamily a s!"{name} image second bits" 16 256 (radius+1)
  checkFamily a s!"{name} response" 1024 256 (radius+height)
  checkFamily a s!"{name} opening" 256 (16*blocks) (2*radius)
  checkFamily a s!"{name} opening first bits" 32 1024 (2*radius)
  checkFamily a s!"{name} opening second bits" 16 256 (2*radius)
  checkFamily a s!"{name} prior digits" 1024 256 16
  checkFamily a s!"{name} prior path" 256 (128*padded) 15
  checkFamily a s!"{name} prior first bits" 32 1024 1
  checkFamily a s!"{name} prior second bits" 16 256 1
  ensure s!"{name} padded image count" (!verifyShape a 256 (128*padded) (radius+8))
  ensure s!"{name} padded opening count" (!verifyShape a 256 (16*padded) (2*radius))
  let setup : Array F := Array.replicate 4096 1
  let impulse : QuadSuccessor.Columns 16 256 := fun i k =>
    if i.val == 0 && k.val == 0 then 1 else 0
  ensure s!"{name} digest" (!verifyRow a setup
    (.digest "IX.Akita.PFold03".toUTF8 "left".toUTF8 "right".toUTF8))
  ensure s!"{name} repeated columns" (!verifyRow a setup (.row wide 16 256 1 0 0))
  ensure s!"{name} wrong setup width" (!verifyRow a setup (.row (!wide) 16 256 1 impulse 0))
  ensure s!"{name} wrong row shape" (!verifyRow a setup (.row wide 16 256 2 impulse 0))
  ensure s!"{name} too large" (!verifyRow a setup (.row wide 16 256 1 (fun _ _ => 2) 0))
  ensure s!"{name} negative overflow" (!verifyRow a setup
    (.row wide 16 256 1 (fun _ _ => -2) 0))
  ensure s!"{name} distinct matrix images" (!verifyRow a setup (.row wide 16 256 1 impulse 0))

private def checkPattern (name : String) (program : Pair.Mask.Program 145)
    (z : LinkDigest.Space) (expected : Bool) : IO Unit := do
  match program with
  | [stage] =>
    ensure s!"{name} gate count" (Pair.Mask.Program.ticks program == 291)
    ensure s!"{name} controls" (stage.n == 144)
    let input := stage.spec.input (ExtractMeter.encode z)
    let matched := (List.finRange stage.n).all fun i => input i == stage.spec.target i
    ensure s!"{name} wire match" (matched == expected)
  | _ => throw (IO.userError s!"{name} expected a single selector stage")

private def checkTag (tag : String) (first second third product : Bool) : IO Unit := do
  let personal := tag.toUTF8
  if p : personal.size = 16 then
    for msg in [ByteArray.empty,"IX.Akita.PLane03IX.Akita.NProd03".toUTF8] do
      if n : msg.size ≤ 2^20+380 then
        let z : LinkDigest.Space := ⟨personal,msg,p,n⟩
        ensure s!"{tag} first lane" ((Pair.laneSelector .first).flag z == first)
        ensure s!"{tag} second lane" ((Pair.laneSelector .second).flag z == second)
        ensure s!"{tag} third lane" (Tail.Sign.router.flag z == third)
        ensure s!"{tag} product" (Tail.Replay.router.flag z == product)
        checkPattern s!"{tag} lane" Tail.Sign.router_program z third
        checkPattern s!"{tag} product" Tail.Replay.router_program z product
      else throw (IO.userError "test message exceeds the oracle port")
  else throw (IO.userError s!"invalid personalization {tag}")

def main : IO Unit := do
  checkProfile .a26 "A26" false 45 64 23040 18359442
  checkProfile .a27 "A27" false 45 64 23040 18359442
  checkProfile .c30 "C30" true 69 128 35328 25112522
  checkTag "IX.Akita.PLane01" true false false false
  checkTag "IX.Akita.PLane02" false true false false
  checkTag "IX.Akita.PLane03" false false true false
  checkTag "IX.Akita.NProd03" false false false true
  for tag in ["IX.Akita.PFold03","IX.Akita.PRoot01","IX.Akita.QFus016","IX.Akita.PLine01",
      "IX.Akita.QRng016","IX.Akita.QSum016","IX.Akita.PLane04","IX.Akita.NProd04"] do
    checkTag tag false false false false
  IO.println "Signed tail checks passed for A26, A27 and C30, all 11 row families and 24 addresses."

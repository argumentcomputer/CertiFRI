import CryptixProofs.CertiAkita.DirectPairCheck
import CryptixProofs.CertiAkita.DirectPairMaskSelectors

/-!
# CPU regression checks for the direct evidence reader

Run on the build host from the proof project with the pinned toolchain.
These inputs exercise rejection and boundary behavior. They are
independent of the six public CheckEnv packet controls.
-/

open Cryptix.CertiAkita
open Cryptix.CertiAkita.Direct
open Cryptix.CertiAkita.Direct.Product.Physical.Pair
open QuadField (F)
open DigitCheck (Edge)

private def ensure (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"failed {name}")

private def shapeChecks (wide : Bool) : IO Unit := do
  let blocks := if wide then 256 else 128
  let positions := if wide then 1024 else 512
  let first := 32768 * (1+65536+65536^2) + positions*64*32768
  let second := 8 * (1+16+16^2+16^3+16^4) + blocks*64*8
  ensure "source response" (checkShape wide 8 1024 (8*positions) first)
  ensure "source one above limit" (!checkShape wide 8 1024 (8*positions) (first+1))
  ensure "source one below limit" (!checkShape wide 8 1024 (8*positions) (first-1))
  ensure "child response" (checkShape wide 8 1024 1024 second)
  ensure "child one above limit" (!checkShape wide 8 1024 1024 (second+1))
  ensure "wrong setup width" (!checkShape (!wide) 8 1024 1024 second)
  ensure "first compression" (checkShape wide 8 32 1024 1)
  ensure "second compression" (checkShape wide 8 16 256 1)
  ensure "wrong degree" (!checkShape wide 8 31 1024 1)
  ensure "wrong digit radius" (!checkShape wide 8 1024 256 17)

private def route (tag msg : ByteArray) (d1 d2 l1 l2 : Bool) : IO Unit := do
  if p : tag.size = 16 then
    if n : msg.size ≤ 2^20+380 then
      let z : LinkDigest.Space := ⟨tag,msg,p,n⟩
      ensure "first digit" ((digitSelector .first).flag z == d1)
      ensure "second digit" ((digitSelector .second).flag z == d2)
      ensure "first signed" ((laneSelector .first).flag z == l1)
      ensure "second signed" ((laneSelector .second).flag z == l2)
    else throw (IO.userError "test message exceeds the oracle port")
  else throw (IO.userError "bad test personalization")

def main : IO Unit := do
  shapeChecks false
  shapeChecks true
  ensure "signed unit" (Check.centered (0:F) 1 == 1)
  ensure "signed wrap" (Check.centered (-8:F) 7 == 15)
  ensure "equal inputs" (!Check.row #[1,2] 8 (d:=2) (n:=1) 0 0)
  ensure "out of range" (!Check.short 7 (d:=2) (n:=1) (fun _ _ => 8) 0)
  ensure "empty selection" ((pickPinned #[] []).isNone)
  let tag := foldTag
  let left := "a".toUTF8
  let right := "b".toUTF8
  ensure "repeated message" (!checkHash tag left left)
  ensure "mismatched digests" (!checkHash tag left right)
  ensure "wrong tag" (!checkHash laneTag left right)
  ensure "failed search" ((pick #[] [.digest tag left left,.digest tag left right]).isNone)
  let first := Edge.first.tag
  let second := Edge.second.tag
  let outer := Fp128.le 8 24
  let inner := Fp128.le 8 16
  route Product.tag (outer ++ inner ++ first) true false false false
  route Product.tag (outer ++ inner ++ second) false true false false
  route Product.tag (outer ++ inner ++ first.extract 0 15) false false false false
  route Product.tag (inner ++ first) false false false false
  route Mask.rangeTag (inner ++ first) true false false false
  route Mask.sumTag (inner ++ second) false true false false
  route Mask.sumTag (inner ++ second.extract 0 15) false false false false
  route TraceLine.tag .empty true true false false
  route (Extract.label .first) .empty false false true false
  route (Extract.label .second) .empty false false false true
  route rootTag (outer ++ inner ++ first) false false false false
  IO.println "Pair evidence checks passed on both widths and eleven address cases."

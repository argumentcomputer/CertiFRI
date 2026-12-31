import Cryptix.CertiAkita.QuadraticRoot
import Cryptix.CertiAkita.AirExample
import Lean

/-!
# Quadratic opening known answers

Use the actual public AIR request. Check both coordinates and all bytes
against the integer reference, then embed the old base-field quickstart
and compare its real part with the original Rust proof.
-/

namespace CryptixTest.CertiAkita.QuadraticRoot

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Example
open Cryptix.CertiAkita.Fp128.QuadraticRoot

private def dense : Grid := Vector.ofFn fun i => Fin.ofNat q (i.val+1)

private def air (s : QuadraticRoot.Setup) (frame expected : ByteArray) : IO Unit := do
  let g := grid rows
  let some req := request? 9 context commitment (Disclosure.prefixBytes frame)
    | throw (IO.userError "AIR request failed")
  let some r := QuadraticRoot.Point.ofCoords? req.point
    | throw (IO.userError "expected 14 coordinates")
  let es := QuadraticRoot.partials g r
  -- The two digests of the partials come from vectors/quadratic_root.py.
  unless r.pack ++ r.tail ++ r.pos ++ r.blocks == req.point &&
      Cryptix.Sha3.sha3_256 (Ext.encodeList es.toList) ==
        le 32 0x38d4f27116bc6e4412eb5c4cd05bcef80b013c671a43d3454fdec75f48a43f91 &&
      req.value.im != 0 && scalar r (digits es) == req.value do
    throw (IO.userError "quadratic partials or scalar mismatch")
  let full := QuadraticRoot.partials dense r
  unless Cryptix.Sha3.sha3_256 (Ext.encodeList full.toList) ==
      le 32 0x2fdc8fb0f8ce4bb28e22644a7c40de5a0dd9abc25b9a9300bb1e228f8968b2da &&
      scalar r (digits full) ==
        ⟨269816100025108157578066369635743943147,40232521313599394820117956617066649124⟩ do
    throw (IO.userError "dense coordinate order mismatch")
  let m := QuadraticRoot.opening s g r
  let b := QuadraticRoot.encode m
  unless b == expected && b.size == 512 && Cryptix.Sha3.sha3_256 b ==
      le 32 0x7905268ba76938ecc8dc32db318f8e44be3f9e6715cb813b594af3ce638b419c &&
      decode? b == some m && check s g req b do
    throw (IO.userError "first quadratic opening message mismatch")
  for i in [0,16,480,496] do
    let big := b.extract 0 i ++ le 16 q ++ b.extract (i+16) b.size
    unless (decode? big).isNone do throw (IO.userError "accepted noncanonical limb")
  unless (decode? (b.push 0)).isNone && (decode? (b.extract 0 511)).isNone &&
      !(check s g {req with value := req.value + Ext.u} b) &&
      !(check s g {req with point := r.coords.take 13} b) &&
      !(check s g {req with point := r.coords ++ [Ext.u]} b) &&
      !(check s g req (b.set! 496 (b[496]! ^^^ 1))) do
    throw (IO.userError "ignored a changed length, coordinate or scalar")

private def base (s : QuadraticRoot.Setup) (proof : ByteArray) : IO Unit := do
  let g := dense
  let r : QuadraticRoot.Point :=
    ⟨[2,3,4,5,6,7,8,9,10,11,12,13,14,15].map Ext.embed, rfl⟩
  let m := QuadraticRoot.opening s g r
  unless Fp128.encode (m.map Ext.re) == proof.extract 0 256 &&
      m.toArray.all (fun y => y.im == 0) && scalar r (digits (QuadraticRoot.partials g r)) ==
        Ext.embed 229377 do
    throw (IO.userError "embedded quickstart disagrees with Rust")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  let some s := setup? seed | throwError "matrix sampler exhausted"
  air s (← IO.FS.readBinFile (dir / "vectors" / "air_public.bin"))
    (← IO.FS.readBinFile (dir / "vectors" / "quadratic_root.bin"))
  base s (← IO.FS.readBinFile (dir / "vectors" / "fp128_dense_14" / "proof.bin"))

end CryptixTest.CertiAkita.QuadraticRoot

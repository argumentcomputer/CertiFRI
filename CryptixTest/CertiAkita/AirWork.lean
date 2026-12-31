import Cryptix.CertiAkita.AirExample
import Cryptix.CertiAkita.AirWorkProver
import Cryptix.CertiAkita.Shallow
import Lean

/-!
# Replay the two extra work checks and compare both AIR profiles

The public trace is unchanged. The first new draw is the mixing nonce
after GKR and nine row draws. The second is the last column nonce.
-/

namespace CryptixTest.CertiAkita.AirWork

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.OuterAir.Example
open Cryptix.CertiBlake2b

private def before : Digest64 := ⟨0,0,0,0,0,0,0xffffffffffffffff,0x1fffffffffffffff⟩
private def boundary : Digest64 := ⟨0,0,0,0,0,0,0,0x2000000000000000⟩

#guard Work.passes before
#guard !Work.passes boundary
#guard (OuterRound.draw? boundary).isSome
#guard (OuterRound.draw? Work.reject).isNone
#guard Work.freshPersonal.size == 16
#guard Work.freshPersonal != Shallow.personal
#guard (Work.search? 0 true .empty).isNone
#guard (Work.search? (2^32 + 1) true .empty).isNone
#guard (Work.prove? 9 (2^32 + 1) context commitment (fun _ _ => 0)).isNone
#guard (Work.prove? 253 0 context commitment (fun _ _ => 0)).isNone

private def check (original b : ByteArray) : IO Unit := do
  let old := Disclosure.prefixBytes original
  let g := grid rows
  let some req := Work.request? 9 context commitment b | throw (IO.userError "work replay")
  let some p := parse? 9 b | throw (IO.userError "AIR parser")
  let value : Ext := ⟨25288954871643181942588959475210621794,264308927198347015163257022580274371948⟩
  unless b.size == old.size && b.size == 11340 && p.encode == b &&
      (b ++ Disclosure.openingBytes original).size == original.size &&
      old.extract 0 8832 == b.extract 0 8832 && p.nonces.extract 36 40 == le 4 133121 &&
      p.nonce.val == le 4 15104 && req.point.length == 14 && req.value == value &&
      req.value == eval req.point (packed 9 (asTrace g)) &&
      Work.passes req.link &&
      Cryptix.Sha3.sha3_256 b ==
        le 32 0x2b173d1a84832bf9cde5ccea15e21f715402b3663799a787ef5beb375ccf811b do
    throw (IO.userError "changed work profile fixture")
  unless (request? 9 context commitment old).isSome &&
      (request? 9 context commitment b).isNone &&
      (Work.request? 9 context commitment old).isNone do
    throw (IO.userError "cross-profile replay")
  let exact : Check := fun cm r bs => cm == commitment && r == req && bs == .empty
  unless Work.verify 9 context commitment b .empty exact &&
      !(Work.verify 9 context commitment b .empty (fun _ _ _ => false)) do
    throw (IO.userError "opening callback")
  -- Both nonces pass the original twelve-bit predicate under AI02.
  -- The final one is accepted by replay with only the new filter omitted.
  let mix12 := b.extract 0 8832 ++ le 4 12409 ++ b.extract 8836 b.size
  let batch12 := b.extract 0 11336 ++ le 4 5352
  unless (requestWith (n := 9) Work.raw context commitment batch12).isSome &&
      (Work.request? 9 context commitment batch12).isNone &&
      (Work.request? 9 context commitment mix12).isNone do
    throw (IO.userError "three-bit work predicate")
  for i in [8796,8832,8835,8836,10312,11336,11339] do
    if (Work.request? 9 context commitment (b.set! i (b[i]! ^^^ 1))).isSome then
      throw (IO.userError s!"accepted change at {i}")
  for bad in [b.push 0,b.extract 0 11339,b.extract 0 8832 ++ old.extract 8832 8836 ++ b.extract 8836 b.size] do
    if (Work.request? 9 context commitment bad).isSome then
      throw (IO.userError "accepted invalid work profile")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  check (← IO.FS.readBinFile (dir / "vectors" / "air_public.bin"))
    (← IO.FS.readBinFile (dir / "vectors" / "air_work.bin"))

end CryptixTest.CertiAkita.AirWork

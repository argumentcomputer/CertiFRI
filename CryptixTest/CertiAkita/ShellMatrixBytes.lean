import Cryptix.CertiAkita.ShellMatrixBytes
import Lean

/-!
# CPU controls for the message-bound matrix equality verifier

The prefix selects whether the last coefficient of the final block
agrees. The distinguishing coefficient lies on the second strand of
the second column. Only the complete prefix 01 00 has equal tables.
-/

namespace CryptixTest.CertiAkita.ShellMatrixBytes

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open Fp128 Fp128.UnitShell ShellMessageMatrix ShellMessage

private def plan := Plan.one .d256 .d512
private def level : Level plan := ⟨0,by decide⟩
private def expected : OuterAir.Paired.Public.Statement :=
  ⟨⟨1,3,5,7,9,11,13,15⟩, Vector.ofFn fun i => Fin.ofNat q (2*i.val+1)⟩

private def blocks (u : Profile) (same : Bool) : Batch u :=
  let values := fun (v : Bool) =>
    Vector.ofFn fun i : Fin 2 => Vector.ofFn fun j : Fin 2 =>
      Vector.ofFn fun k : Fin (2*u.d) =>
        if v && i.val = 1 && j.val = 1 && k.val+1 = 2*u.d then (1 : F)
        else if k.val = 0 then 7 else 0
  ⟨2,2,2,by decide,by decide,values false,values (!same)⟩

private def tables : Family plan (bounded plan 2) := fun m =>
  blocks _ (m.2.2.bytes == ByteArray.mk #[1,0])

private def check : IO Unit := do
  let some m := message? plan 2 level expected (ByteArray.mk #[1,0])
    | throw (IO.userError "invalid positive prefix")
  let build := parentInput plan (bounded plan 2)
  let f := Bytes.verify plan 2 level expected tables
  let good := build m 0
  unless good.size = 386 && f good do
    throw (IO.userError "equal tables rejected")
  if f (good.extract 0 385) then
    throw (IO.userError "different tables accepted")
  let alternate := {expected with claim := .zero}
  for bs in [build m 1, build (m.1,alternate,m.2.2) 0, good ++ ByteArray.mk #[0],
      good.extract 0 383, ByteArray.empty] do
    if f bs then throw (IO.userError "invalid or unauthorized statement accepted")
  let other := {expected with cm := Vector.ofFn fun _ => 0}
  if Bytes.verify plan 2 level other tables good then
    throw (IO.userError "different trusted commitment accepted")

run_cmd check

end CryptixTest.CertiAkita.ShellMatrixBytes

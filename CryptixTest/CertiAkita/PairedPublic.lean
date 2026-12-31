import Cryptix.CertiAkita.PairedPublicPolicy
import Lean

/-!
# Statement-scoped public AFQ2 byte vector

The altered-claim test deliberately uses a constant context. That
keeps the public AIR coefficients fixed and isolates the transcript
binding. Both old-domain substitutions must fail independently.
-/

namespace CryptixTest.CertiAkita.PairedPublicCases

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Fp128
open Cryptix.CertiBlake2b

private def st : Paired.Public.Statement := ⟨Example.context.anchor,Example.commitment⟩

private def flip (a : ByteArray) (i : Nat) := a.set! i (a[i]! ^^^ 1)

private def checkFrame (bs old : ByteArray) : IO Unit := do
  unless bs.size == 97539 && Cryptix.Sha3.sha3_256 bs ==
      le 32 0x69b623c10b254f78ee50995e3f5cd52d0a4d5dd1a54f5decefb5b5ad1865cc18 do
    throw (IO.userError "wrong APQ2 fixture")
  let some (actual,inner) := Paired.Public.parse? bs
    | throw (IO.userError "APQ2 frame rejected")
  unless actual == st && Paired.Public.encode actual inner == bs && inner.size == 97215 &&
      inner.extract 0 4 == Paired.header && inner.extract 4 8 == le 4 279462 do
    throw (IO.userError "invalid claim, commitment or AFQ2 body")
  for i in [0,1,2,3] do
    if (Paired.Public.parse? (flip bs i)).isSome then
      throw (IO.userError "APQ2 magic")
  for n in [0,4,67,68,323] do
    if (Paired.Public.parse? (bs.extract 0 n)).isSome then
      throw (IO.userError s!"short APQ2 scope at {n}")
  for j in [0:16] do
    let i := 68+16*j
    let changed := bs.extract 0 i ++ le 16 q ++ bs.extract (i+16) bs.size
    if (Paired.Public.parse? changed).isSome then
      throw (IO.userError s!"noncanonical commitment coefficient {j}")
  let padding := ByteArray.mk (Array.replicate (99999-bs.size) 0)
  unless (Paired.Public.parse? (bs ++ padding)).isSome &&
      (Paired.Public.parse? ((bs ++ padding).push 0)).isNone do
    throw (IO.userError "APQ2 strict byte ceiling")
  let some s := setup? seed | throw (IO.userError "AFQ2 setup exhausted")
  let context := fun _ : Digest64 => Example.context
  unless Paired.Public.verify s context bs do
    throw (IO.userError "positive APQ2 frame rejected")
  unless Paired.Public.verifyFor st s context bs do
    throw (IO.userError "APQ2 rejected the expected public statement")
  if Paired.Public.verifyFor {st with claim := .zero} s context bs ||
      Paired.Public.verifyFor {st with cm := Vector.replicate 16 0} s context bs ||
      Paired.Public.verifyAuthorized (fun _ => false) s context bs then
    throw (IO.userError "APQ2 ignored the caller authorization policy")
  for bad in [flip bs 4,flip bs 67,flip bs 68,flip bs 328,bs.push 0,bs.extract 0 (bs.size-1),
      Paired.Public.encode st old,old] do
    if Paired.Public.verify s context bad then
      throw (IO.userError "APQ2 changed scope, work, boundary or legacy frame accepted")
  if Paired.Public.verifyWith (fun _ => Work.raw) Paired.Public.fold s context bs ||
      Paired.Public.verifyWith Paired.Public.raw (fun _ => Paired.blake) s context bs then
    throw (IO.userError "APQ2 accepted an unscoped AIR or fold oracle")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  checkFrame (← IO.FS.readBinFile (dir / "vectors" / "paired_public.bin"))
    (← IO.FS.readBinFile (dir / "vectors" / "paired_fold.bin"))

end CryptixTest.CertiAkita.PairedPublicCases

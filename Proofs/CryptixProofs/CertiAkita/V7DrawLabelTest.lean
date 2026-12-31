import CryptixProofs.CertiAkita.V7DrawLabelSize
import Lean

/-!
# First-absorption parser controls

A synthetic two-circuit preamble exercises the actual observation
encoding. The second circuit has a fixed trace. These inputs do not
include a STARK body or purport to verify a computation.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

namespace Regression

private def sys : Sys where
  circuits := #[{(default : Circuit Goldilocks) with mainWidth := 2, maxConstraintDegree := 2},
    {(default : Circuit Goldilocks) with
      mainWidth := 1, preprocessedHeight := 4, preprocessedWidth := 1, maxConstraintDegree := 2}]
  preprocessedIndices := #[none,some 0]
  preprocessedCommit := some default
  fri := ⟨3,8,4,187,0,28⟩
  maxLogDegree := 29

private def vk : Digest64 := ⟨1,2,3,4,5,6,7,8⟩
private def root : Digest64 := ⟨9,10,11,12,13,14,15,16⟩
private def row : Array Goldilocks := Array.ofFn fun i : Fin 18 => Goldilocks.ofNat (i.val+1)
private def h : Header := ⟨#[true,true],root,#[5,2],#[row]⟩
private def msg : BatchMessage Goldilocks := ⟨#[.ofNat 7,.ofNat 8],.ofNat 11⟩
private def p : Pre := ⟨#[h],#[]⟩

private def flip (u : ByteArray) (i : ℕ) := u.set! i (u.get! i ^^^ 1)

private def rewriteAt (bs : ByteArray) (i v : ℕ) :=
  bs.extract 0 i ++ ByteArray.mk (encU64 v).toArray ++ bs.extract (i+8) bs.size

private def check : IO Unit := do
  let b := Physical.dynamicBounds
  let body := pending sys vk p
  let key := Physical.Key.absorb 1 default body
  let full := Physical.payload key
  let checkPolicy := policy? sys b vk (encodeClaims #[row])
  unless FixedKey.check sys b && (front sys vk).size == 280 &&
      body.size == 552 && full.size == 624 && (checkPolicy key).isSome &&
      (readPayload? sys vk default full).isSome do
    throw (IO.userError "physical lengths or approved preamble")
  let some decoded := read? sys vk body | throw (IO.userError "decode preamble")
  unless pending sys vk decoded == body && scope decoded == encodeClaims #[row] do
    throw (IO.userError "first-message exact bytes")
  for changed in [flip body 0,flip body 87,flip body 104,flip body 279,
      rewriteAt body 280 2,rewriteAt body 360 1,rewriteAt body 392 19,
      rewriteAt body 400 Goldilocks.order,body.extract 0 551,body.push 0] do
    if (read? sys vk changed).isSome then
      throw (IO.userError "malformed pending bytes accepted")
  if (read? sys root body).isSome || (readPayload? sys vk root full).isSome ||
      (checkPolicy (.absorb 2 default body)).isSome || (checkPolicy (.squeeze 1 default 0)).isSome ||
      (checkPolicy (.absorb 1 default (flip body 400))).isSome ||
      (checkPolicy (.absorb 1 default (rewriteAt body 368 30))).isSome then
    throw (IO.userError "wrong key, predecessor, type, round, claim, or degree")
  let inactive : Pre := ⟨#[{h with active := #[true,false],logDegrees := #[5]}],#[]⟩
  let off := pending sys vk inactive
  unless (read? sys vk off).isSome && (checkPolicy (.absorb 1 default off)).isNone do
    throw (IO.userError "inactive fixed trace")
  let alt : Pre := ⟨#[{h with claims := #[row.extract 0 9,row.extract 9 18]}],#[msg]⟩
  let altBytes := pending sys vk alt
  let altKey := Physical.Key.absorb 1 default altBytes
  let wider := {b with claims := 2,messages := 1}
  unless (policy? sys wider vk (scope alt) altKey).isSome &&
      (policy? sys wider vk (scope p) altKey).isNone &&
      (checkPolicy altKey).isNone && altBytes != body do
    throw (IO.userError "length-prefixed claim partition or message")
  for v in [⟨#[{h with stage1Commit := vk}],#[]⟩,⟨#[{h with logDegrees := #[4,2]}],#[]⟩,
      ⟨#[h],#[msg]⟩,⟨#[h],#[{msg with multiplicity := .ofNat 12}]⟩] do
    let more := pending sys vk v
    unless more != body && (read? sys vk more).isSome do
      throw (IO.userError "alternate well-formed preamble")

run_cmd check

end Regression

end Cryptix.CertiAkita.V7.DrawLabel

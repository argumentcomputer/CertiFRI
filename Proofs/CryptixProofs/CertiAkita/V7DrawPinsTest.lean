import CryptixProofs.CertiAkita.V7DrawPins
import Lean

/-!
# Physical pin message regression

Two active circuits use one row of two main values and one row of
one fixed and one main value. The message is exactly twenty scalar
words. No row lengths or independent salts enter the absorption.
-/

namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)
open DrawLabel (Pre)

namespace Regression

private def sys : Sys where
  circuits := #[{(default : Circuit Goldilocks) with mainWidth := 2, maxConstraintDegree := 2},
    {(default : Circuit Goldilocks) with
      mainWidth := 1, preprocessedHeight := 4, preprocessedWidth := 1, maxConstraintDegree := 2}]
  preprocessedIndices := #[none,some 0]
  preprocessedCommit := some default
  fri := ⟨3,8,4,187,0,28⟩
  maxLogDegree := 29

private def pre : Pre := ⟨#[⟨#[true,true],default,#[5,2],#[]⟩],#[]⟩

private def elem (i : ℕ) : GoldilocksExt5 :=
  ⟨.ofNat i,.ofNat (i+1),.ofNat (i+2),.ofNat (i+3),.ofNat (i+4)⟩

private def sample : Pins := #[#[#[elem 1,elem 6],#[elem 11,elem 16]]]

private def check : IO Unit := do
  let msg := pending sample
  let expected := ByteArray.mk ((List.range 20).flatMap fun i => encU64 (i+1)).toArray
  unless msg == expected && msg.size == 160 && pinsOk sys pre sample do
    throw (IO.userError "wrong physical quintic order")
  let some rows := read? sys pre msg | throw (IO.userError "failed to decode pins")
  unless rows == sample && pending rows == msg do
    throw (IO.userError "reconstructed layout differs")
  for i in [0:20] do
    let changed := msg.extract 0 (8*i) ++ ByteArray.mk (encU64 Goldilocks.order).toArray ++
      msg.extract (8*i+8) msg.size
    if (read? sys pre changed).isSome || (readFlat? changed).isSome then
      throw (IO.userError s!"noncanonical Goldilocks coordinate {i}")
  for bad in [msg.push 0,msg.extract 0 159,msg.extract 0 120,msg ++ msg] do
    if (read? sys pre bad).isSome then
      throw (IO.userError "trailing or missing pin bytes")
  let alt : Pre := ⟨#[⟨#[true,false],default,#[5],#[]⟩],#[]⟩
  if (read? sys alt msg).isSome then
    throw (IO.userError "ignored preamble shape")
  let sameFlat := #[#[#[elem 1],#[elem 6,elem 11,elem 16]]]
  unless pending sameFlat == msg && !pinsOk sys pre sameFlat do
    throw (IO.userError "layout was not fixed by active widths")

run_cmd check

end Regression

end Cryptix.CertiAkita.V7.DrawPins

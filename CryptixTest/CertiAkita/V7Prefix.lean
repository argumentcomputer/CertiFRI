import Cryptix.CertiAkita.V7Prefix
import Cryptix.CertiAkita.V7System
import Lean

/-!
# Synthetic v7 preambles

These tests exercise the byte policy on its own. The suffix is
deliberately arbitrary because the full verifier checks it separately.
-/

namespace CryptixTest.CertiAkita.V7PrefixCases

open Cryptix.CertiAkita.V7 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire

private def sys : Profile.Key where
  circuits := #[{ (default : Circuit Goldilocks) with
    mainWidth := 1, maxConstraintDegree := 2, preprocessedHeight := 8, preprocessedWidth := 1 }]
  preprocessedIndices := #[some 0]
  preprocessedCommit := some default
  fri := ⟨4,8,3,136,0,28⟩
  maxLogDegree := 28

private def limits : BatchBounds := ⟨1,1,1,2,8,0⟩
private def root : Digest64 := ⟨1,2,3,4,5,6,7,8⟩
private def cs : Array (Array Goldilocks) := #[#[.ofNat 19,.ofNat 20]]
private def msg : BatchMessage Goldilocks := ⟨#[.ofNat 3,.ofNat 9],.ofNat 17⟩

private def wire : ByteArray :=
  ⟨(encU64 1 ++ encU64 1 ++ [1] ++ encU64 1 ++ root.toBytes.data.toList ++
    encU64 1 ++ [3] ++ encClaims cs ++ encMessages #[msg]).toArray⟩

private def replace (pos : Nat) (v : List UInt8) : ByteArray :=
  wire.extract 0 pos ++ ⟨v.toArray⟩ ++ wire.extract (pos+v.length) wire.size

private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"v7 prefix {name}")

private def fixed : IO Unit := do
  let c := sys.circuits.getD 0 default
  let key := fun circuit => {sys with circuits := #[circuit]}
  require "fixed key" (FixedKey.check sys limits)
  require "field range" (FixedKey.check sys {limits with len := Goldilocks.order-1} &&
    !FixedKey.check sys {limits with len := Goldilocks.order})
  require "height" (FixedKey.check {sys with maxLogDegree := 3} limits &&
    !FixedKey.check {sys with maxLogDegree := 2} limits)
  require "fixed column" (!FixedKey.check {sys with preprocessedIndices := #[none]} limits)
  require "main column" (!FixedKey.check (key {c with mainWidth := 0}) limits)
  let plain := fun node => key {c with graph := ⟨#[node],#[],#[⟨0,#[0]⟩]⟩}
  require "lookup dependence" (FixedKey.check (plain .isFirstRow) limits &&
    !FixedKey.check (plain (.pub 0)) limits)

private def tests : IO Unit := do
  fixed
  let read := Prefix.read? sys limits
  let pass := Prefix.check sys limits
  require "size" (wire.size == 170)
  for tail in [ByteArray.empty,⟨#[255,1,0,4]⟩,⟨Array.replicate 65536 0xff⟩] do
    let raw := wire ++ tail
    let some ((h,ms),n) := read raw | throw (IO.userError "v7 prefix decode")
    let some m := ms[0]? | throw (IO.userError "v7 prefix missing message")
    require "header" (h.active == #[true] && h.stage1Commit == root &&
      h.logDegrees == #[3] && h.claims == cs)
    require "message" (ms.size == 1 && m.args == msg.args && m.multiplicity == msg.multiplicity)
    require "suffix" (n == wire.size && raw.extract n raw.size == tail)
    require "pass" (pass raw)
  for i in [0,8,89,98,106,130,138] do
    let bad := replace i (encU64 (2^64-1))
    require s!"oversized vector at {i}" ((Prefix.stop? sys limits bad).isNone &&
      (read bad).isNone && !pass bad)
  for i in [114,122,146,154,162] do
    let bad := replace i (encU64 Goldilocks.order)
    require s!"noncanonical field at {i}" ((read bad).isNone && !pass bad)
  for bad in [replace 16 [2],replace 17 (encU64 2),replace 17 (encU64 0)] do
    require "noncanonical header" ((read bad).isNone && !pass bad)
  for n in [:wire.size] do
    let short := wire.extract 0 n
    require s!"truncation at {n}" ((read short).isNone && !pass short)
  for B in [{limits with shards := 0},{limits with claims := 0},
      {limits with messages := 0},{limits with len := 1}] do
    require "preflight bound" ((Prefix.stop? sys B wire).isNone && !Prefix.check sys B wire)
  let inactive := replace 16 [0]
  require "fixed activity" ((read inactive).isSome && !pass inactive)
  require "row count" (!Prefix.check sys {limits with rows := 7} wire)
  let large := {limits with rows := 2^28}
  require "degree limit" (Prefix.check sys large (replace 97 [27]) &&
    !Prefix.check sys large (replace 97 [28]))
  let wide := {sys with fri := {sys.fri with numQueries := 142}}
  require "wide schedule" (Prefix.check wide large (replace 97 [28]))
  require "FRI preparation" (!Prefix.check {sys with fri := {sys.fri with numQueries := 130}}
    limits wire)

run_cmd tests

end CryptixTest.CertiAkita.V7PrefixCases

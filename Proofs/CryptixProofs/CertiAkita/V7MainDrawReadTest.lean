import CryptixProofs.CertiAkita.V7MainDrawRead
import Lean

/-!
# Byte-level checks for the two shard message decoders

The synthetic shard supplies actual stage-two and quotient digests,
two accumulator values and a fixed γ. Its remaining fields are unused
by these two decoders. No proof acceptance is asserted.
-/

namespace Cryptix.CertiAkita.V7.MainDraw.Regression

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

private def field (i : ℕ) : GoldilocksExt5 :=
  ⟨.ofNat i,.ofNat (i+1),.ofNat (i+2),.ofNat (i+3),.ofNat (i+4)⟩

private def exampleShard : DrawPins.Shard :=
  ⟨#[true,true],default,⟨6,7,8,9,10,11,12,13⟩,⟨24,25,26,27,28,29,30,31⟩,
    #[field 14,field 19],#[12,12],#[],#[],#[],#[],⟨#[],#[],#[],#[],#[],0⟩⟩

private def run : IO Unit := do
  let π := exampleShard
  let γ := field 1
  let α := alphaBytes γ 0 π
  let ζ := zetaBytes π
  let expected := (List.range 24).flatMap fun n =>
    encU64 (if n < 5 then n+1 else if n == 5 then 0 else n)
  unless α == ByteArray.mk expected.toArray && α.size == 192 do
    throw (IO.userError "wrong stage-two message layout")
  unless ζ == ByteArray.mk (((List.range 8).flatMap fun n => encU64 (n+24)).toArray) do
    throw (IO.userError "wrong quotient digest layout")
  unless readAlpha? α == some (γ,π.stage2Commit,π.intermediateAccumulators) &&
      readZeta? ζ == some π.quotientCommit do
    throw (IO.userError "wrong shard message decoding")
  for n in [0:24] do
    let changed := α.extract 0 (8*n) ++ ByteArray.mk (encU64 Goldilocks.order).toArray ++
      α.extract (8*n+8) α.size
    unless (readAlpha? changed).isSome == (6 ≤ n && n < 14) do
      throw (IO.userError s!"wrong coordinate check at word {n}")
  for bad in [α.extract 0 111, α.extract 0 191, α.push 0, alphaBytes γ 1 π] do
    if (readAlpha? bad).isSome then throw (IO.userError "bad singleton input accepted")
  for bad in [ζ.extract 0 63, ζ.push 0] do
    if (readZeta? bad).isSome then throw (IO.userError "bad digest length accepted")
  unless readAlpha? (α.extract 0 112) == some (γ,π.stage2Commit,#[]) do
    throw (IO.userError "empty accumulator list failed to decode")

run_cmd run

end Cryptix.CertiAkita.V7.MainDraw.Regression

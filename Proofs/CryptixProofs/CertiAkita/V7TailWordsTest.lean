import CryptixProofs.CertiAkita.V7TailWordsProjection
import Lean

/-!
# Physical query tail regression tests

Synthetic answers put the word position in the low 32 bits, with
the higher bits also set. The first word is tested on both sides
of the 28-bit mask. These tests check state and layout only.
-/

namespace Cryptix.CertiAkita.V7.Tail.Words

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle OracleComp
open Physical (Hash State word rawWord bytes)

namespace Regression

private def root : Digest64 := ⟨3,5,7,11,13,17,19,23⟩

private def source (fail : Bool) : Hash
  | .absorb _ _ _ => root
  | .squeeze _ _ c =>
    let n := 8*c + 0x100000000
    let x := if c == 0 then 0x10000000 + (if fail then 1 else 0) else n
    ⟨x,n+1,n+2,n+3,n+4,n+5,n+6,n+7⟩

private def initial : State :=
  ⟨⟨.v7TranscriptAbsorbBatch,.v7TranscriptSqueezeBatch,default,8,
    ByteArray.mk #[42],0xffffffffffffffff,#[91,92,93,94,95,96,97,98],3⟩,true⟩

private def check (fail : Bool) (h : ℕ) : IO Unit := do
  let H := source fail
  let poly := #[GoldilocksExt5.zero]
  let w := Goldilocks.ofNat 3
  let a := [3,2]
  let s := entry H initial a poly w
  let c := program s h 187
  let (t,r) := c.run H
  let indices := (List.range 187).map fun j => (j+1) % (2^h)
  let expected := (!fail,indices)
  unless s.pending.size == 65 && r == some expected && result H initial a poly w h 187 == expected do
    throw (IO.userError "wrong power-of-work result, witness framing or query positions")
  unless t.outPos == 4 && t.outWords.size == 8 && t.squeezeCtr == 24 &&
      t.state == root && t.round == 9 && t.pending.isEmpty do
    throw (IO.userError "incorrect buffer or counter state after 188 reads")
  let ks := (OracleReplay.trace H c).map Prod.fst
  let expectedKeys := key initial a poly w ::
    ((List.range 24).map fun i => Physical.Key.squeeze 9 root i.toUInt64)
  unless ks == expectedKeys do
    throw (IO.userError "unexpected physical call sequence")

private def all : IO Unit := do
  for h in [0,3,32] do
    check false h
    check true h

run_cmd all

end Regression

end Cryptix.CertiAkita.V7.Tail.Words

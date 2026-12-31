import Cryptix.CertiAkita.OuterHash
import Cryptix.CertiAkita.OuterChain

/-! Empty, aligned and partial final blocks and an actual sum-check query. -/

namespace CryptixTest.CertiAkita.OuterHash

open Cryptix.CertiAkita Cryptix.CertiBlake2b
open Cryptix.CertiAkita.OuterBlake.Hash

private def verifySize (n expected : Nat) : Bool := Id.run do
  let b := ByteArray.mk (Array.ofFn (n := n) fun i => i.val.toUInt8)
  let ts := trace initState512Plain b
  let digest := Cryptix.CertiBlake2b.hash b
  return ts.length == expected && check initState512Plain b ts digest &&
    !check initState512Plain b ts.dropLast digest

#guard verifySize 0 1 && verifySize 128 1 && verifySize 129 2 && verifySize 256 2

private def query : Bool := Id.run do
  let m : OuterRound.Message := ⟨0,[1,1,1,1]⟩
  let packet := m.encode (Fp128.le 4 19)
  let k : OuterRound.Key .air 22 := ⟨.zero,.zero,0,packet,[1,0], by
    simp [packet, m, OuterRound.Message.encode, Fp128.le_size, OuterRound.Stage.size,
      OuterRound.Stage.degree], by decide⟩
  let init := initState512 ByteArray.empty OuterRound.personal
  let ts := trace init k.input
  let first :: rest := ts | return false
  let forged := {first with digest := {first.digest with w2 := first.digest.w2 ^^^ 1}}
  return k.input.size == 390 && ts.length == 4 && check init k.input ts k.blake &&
    !check init k.input (forged :: rest) k.blake &&
    !check init k.input (rest ++ [first]) k.blake &&
    !check init k.input (ts ++ [first]) k.blake

#guard query

end CryptixTest.CertiAkita.OuterHash

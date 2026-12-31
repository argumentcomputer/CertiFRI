import CryptixProofs.CertiAkita.V7RecoverTensorEval
import Lean

/-!
# Tensor cursor and opening-value regression

The first word is a rejected Goldilocks representative. A column draw
then consumes positions 1 through 5 and the opening draw continues at
position 6 in the same digest, crossing the next block boundary.
-/

namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)

namespace Regression

private def data (i : UInt64) : Digest64 :=
  let k := i*8
  ⟨if i == 0 then 0xffffffffffffffff else k,k+1,k+2,k+3,k+4,k+5,k+6,k+7⟩

private def failed : Stream := fun _ =>
  ⟨0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,
    0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff⟩

private def check : IO Unit := do
  let p : FriParams := ⟨3,8,4,187,0,28⟩
  let shape : ClaimShape := [[⟨10,2,2⟩]]
  let x : GoldilocksExt5 := ⟨.ofNat 1,.ofNat 2,.ofNat 3,.ofNat 4,.ofNat 5⟩
  let y : GoldilocksExt5 := ⟨.ofNat 6,.ofNat 7,.ofNat 8,.ofNat 9,.ofNat 10⟩
  let some result := evaluate? p shape data | throw (IO.userError "unexpected rejection")
  unless result.colChallenges == #[x] && result.openChallenges == #[y] &&
      result.colWeights == #[1,x] && result.openWeights == #[1,y] do
    throw (IO.userError "tensor values or weights disagree")
  unless (evaluate? p shape failed).isNone && (evaluate? p [] failed).isSome do
    throw (IO.userError "wrong behavior for exhaustion or an empty request")
  let bs := valuesBytes #[x,y]
  unless bs.size == 80 && readValues? bs == some #[x,y] &&
      (readValues? (bs.push 0)).isNone && (readValues? (bs.extract 0 79)).isNone do
    throw (IO.userError "wrong opening value framing")
  let bad := ByteArray.mk (Wire.encU64 Goldilocks.order).toArray ++ bs.extract 8 80
  if (readValues? bad).isSome then throw (IO.userError "noncanonical field was decoded")

run_cmd check

end Regression

end Cryptix.CertiAkita.V7.RecoverTensor

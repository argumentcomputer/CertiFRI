import Cryptix.CertiAkita.ColumnCheck

/-!
# fp128 column-sampling checks

The test opening callback evaluates the declared table independently.
Use a nonzero row point and all twenty live columns.
-/

namespace CryptixTest.CertiAkita.ColumnCheck

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiBlake2b

private def values : Vector F 20 := Vector.ofFn fun i => Fin.ofNat q (i.val + 3)

-- Two rows [i+1, i+2] interpolate to i+3 at 2.
private def table (i : Nat) : F :=
  if i < 40 then Fin.ofNat q (i/2 + 1 + i%2) else 0

private def exactAt (r : List F) (v : F) := mle r table == v

private def digest : Digest64 := ⟨2, 0, 3, 0, 5, 0, 7, 0⟩

#guard ColumnBatch.powers 6 (2 : F) == [2, 4, 16, 256, 65536, 4294967296]
#guard ColumnBatch.checkThree [2] values exactAt digest
#guard !(ColumnBatch.checkThree [2] (values.set 0 42) exactAt digest)

-- The fourth slot is ignored. Each of the first three must be canonical.
private def lo : UInt64 := 0xffffffff95dc7fe1
private def hi : UInt64 := 0xffffffffffffffff
#guard (Qrom.packWord lo hi).val == q
#guard ColumnBatch.checkThree [2] values exactAt { digest with w6 := lo, w7 := hi }
#guard ColumnBatch.checkThree [2] values exactAt { digest with w0 := lo-1, w1 := hi }
#guard !(ColumnBatch.checkThree [2] values exactAt { digest with w0 := lo, w1 := hi })
#guard !(ColumnBatch.checkThree [2] values exactAt { digest with w2 := lo, w3 := hi })
#guard !(ColumnBatch.checkThree [2] values exactAt { digest with w4 := lo, w5 := hi })

-- Refuse a callback which agrees only on the first two requests.
#guard !(ColumnBatch.checkThree [2] values
  (fun r _ => r == [2,2,4,16,256,65536,4294967296] || r == 2 :: ColumnBatch.powers 6 (3 : F))
  digest)

end CryptixTest.CertiAkita.ColumnCheck

import Cryptix.CertiAkita.ShellProfile

/-!
# Signed unit shell decoder checks

Compare small masks against the Pascal-based reference and check exact
positions at the boundaries of the 267-bit slot.
-/

namespace CryptixTest.CertiAkita.UnitShell

open Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.Fp128.UnitShell Cryptix.CertiBlake2b

private def roundTrip (d w k : Nat) (slot : Fin (2^k)) : Bool :=
  let v := decode d w k slot
  (v.toList.filter Sparse.isUnit).length == w && v.toList.all allowed &&
    encode w v == slot.val

-- Empty, impossible and fully supported weights.
#guard roundTrip 0 0 0 0 && roundTrip 7 0 0 0
#guard capacity 3 4 == 0 && capacity 7 0 == 1 && capacity 7 7 == 128
#guard (List.finRange 32).all (roundTrip 5 5 5)
#guard [0,1,-1].all allowed && !allowed 2 && !allowed (-2)

-- Low bits choose the signs independently in increasing coefficient order.
#guard (decode 4 2 4 0).toList == [1,1,0,0]
#guard (decode 4 2 4 5).toList == [-1,0,1,0]
#guard (decode 4 2 4 10).toList == [0,1,-1,0]
#guard (decode 4 2 4 15).toList == [-1,0,0,-1]

#guard (List.finRange 256).all fun x =>
  let mask := (Sparse.unrank 7 3 (x.val / 8)).reverse
  (decode 7 3 8 x).toList == Sparse.expand mask [] x.val 0 && roundTrip 7 3 8 x

set_option exponentiation.threshold 268

private def support (v : Vector F 256) : List Nat :=
  (List.range 256).filter fun i => v[i]?.getD 0 != 0

#guard support (decode 256 64 267 0) == List.range 64
#guard support (decode 256 64 267 (2^64)) == List.range 63 ++ [64]

-- The largest slot uses colex rank 2^203−1 and all 64 signs are negative.
private def last : Fin (2^267) := ⟨2^267-1, by decide⟩

#guard support (decode 256 64 267 last) ==
  [0,4,11,13,18,24,26,32,34,40,42,46,47,48,50,53,58,59,62,65,66,71,76,78,
    90,93,95,110,112,113,114,118,119,134,135,137,139,142,144,145,161,162,165,
    177,179,181,182,188,190,195,198,204,210,215,216,221,222,225,231,240,241,246,252,254]
#guard ((decode 256 64 267 last).toList.filter (· == -1)).length == 64
#guard [0, 1, 2^63, 2^64-1, 2^64, 2^266, last].all (roundTrip 256 64 267)

private def profiles : List Profile := [.d256, .d512, .d1024, .d2048]

#guard profiles.map (fun p => (p.d,p.w,p.k)) ==
  [(256,64,267), (512,46,265), (1024,38,268), (2048,32,265)]

-- The first four words have distinct values to detect swapped limbs.
-- Bit 12 of the fifth word and all later words are unused in every profile.
private def digest : Digest64 := ⟨13,17,19,23,29,0,0,0⟩
private def wider : Digest64 := {digest with w4 := 4096+29, w5 := 37, w6 := 41, w7 := 43}
private def allBits : Digest64 := ⟨~~~0,~~~0,~~~0,~~~0,~~~0,~~~0,~~~0,~~~0⟩

private def checkProfile (p : Profile) : Bool :=
  let low := 13 + 2^64 * (17 + 2^64 * (19 + 2^64 * 23))
  let result := draw p digest
  (slot p digest).val == low + 2^256 * 29 &&
    result == draw p wider &&
    result != draw p {digest with w4 := 30} &&
    encode p.w result == (slot p digest).val &&
    (slot p allBits).val == 2^p.k-1 &&
    roundTrip p.d p.w p.k (slot p allBits)

#guard profiles.all checkProfile

end CryptixTest.CertiAkita.UnitShell

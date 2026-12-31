import Cryptix.CertiAkita.AirKeyCodec
import Cryptix.CertiAkita.Air
import Cryptix.CertiAkita.OuterV2Cost

/-!
# Challenge input sizes for a successful committed AIR verification

Each four-byte nonce is checked once. The commitment and statement
hashes, setup and opening checks have separate costs.
-/

namespace Cryptix.CertiAkita.OuterAir.Cost

open OuterGkr

def draws (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, k+1 => (422 + n*32 + i*32) :: draws n (i+1) k

def rounds (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, k+1 => (712 + n*64 + i*32) :: rounds n (i+1) k

def schedule (n : Nat) :=
  V2.Cost.schedule (n+5) ++ (draws n 0 n ++
    ((422 + n*32 + n*32) :: (rounds n 0 n ++ [1446 + 64*n])))

def compressions (n : Nat) := ((schedule n).map V2.Cost.blocks).sum

theorem schedule_length (n : Nat) : (schedule n).length = queries n := by
  have len (i k : Nat) : (draws n i k).length = k ∧ (rounds n i k).length = k := by
    induction k generalizing i with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      rw [draws,rounds,List.length_cons,List.length_cons,(ih (i+1)).1,(ih (i+1)).2]
      exact ⟨rfl,rfl⟩
  simp only [schedule, queries, List.length_append, V2.Cost.schedule_length, List.length_cons,
    (len 0 n).1, (len 0 n).2, List.length_nil]
  omega

theorem counts :
    (schedule 9).sum = 69156 ∧ compressions 9 = 587 ∧
    byteSize 22 = 36096 ∧ queries 22 = 256 ∧
    (schedule 22).sum = 330525 ∧ compressions 22 = 2723 := by decide +kernel

end Cryptix.CertiAkita.OuterAir.Cost

import Cryptix.CertiAkita.QuadSetup

/-!
# Short SHAKE256 requests agree with longer requests

The page reader uses a shorter XOF request for the last partial page.
The proof follows the actual BlackQuartz squeeze loop and compares
successive prefixes of the same sequence of full rate blocks.
-/

namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)


open BlackQuartz.Shake256 (State rateBytes squeezeBlock keccakF1600 squeezeLoop)

def Coherent (xof : Xof) : Prop :=
  ∀ input m n, m ≤ n → (xof input n).extract 0 m = xof input m

private def tape (s : State) : Nat → List UInt8
  | 0 => []
  | k+1 => (squeezeBlock s).data.toList ++ tape (keccakF1600 s) k

private def fuel (n : Nat) := (n + rateBytes - 1) / rateBytes + 1

private theorem enough (n : Nat) : n ≤ fuel n * 136 := by
  unfold fuel rateBytes
  omega

private theorem block_length (s : State) : (squeezeBlock s).data.toList.length = rateBytes := by
  rw [Array.length_toList]
  exact Sha3.squeezeBlock136_size s

attribute [local irreducible] squeezeBlock keccakF1600

private theorem tape_length (s : State) (k : Nat) : (tape s k).length = k * 136 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [tape,List.length_append,block_length,ih,Nat.succ_mul,Nat.add_comm]
    rfl

private theorem tape_extends (s : State) (j k : Nat) (le : j ≤ k) :
    ∃ tail, tape s k = tape s j ++ tail := by
  induction j generalizing s k with
  | zero => exact ⟨tape s k,rfl⟩
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨tail,eq⟩ := ih (keccakF1600 s) k (Nat.le_of_succ_le_succ le)
      refine ⟨tail,?_⟩
      simp only [tape,eq,List.append_assoc]

private theorem squeeze_words (s : State) (n : Nat) (a : ByteArray) (k : Nat) :
    (squeezeLoop s n a k).data.toList = a.data.toList ++ (tape s k).take n := by
  induction k generalizing s n a with
  | zero => simp [squeezeLoop,tape]
  | succ k ih =>
    rw [squeezeLoop,tape]
    by_cases empty : n = 0
    · simp [empty]
    rw [ite_eq_right (by simpa using empty : ¬(n == 0) = true)]
    dsimp only
    by_cases last : n ≤ rateBytes
    · have cut : n ≤ (squeezeBlock s).data.toList.length := by rw [block_length]; exact last
      have take : Nat.min n rateBytes = n := Nat.min_eq_left last
      rw [take,ite_eq_left (Nat.le_refl n),
        List.take_append_of_le_length cut]
      split
      · rename_i full
        have len : (squeezeBlock s).data.toList.length ≤ n := by
          rw [block_length,beq_iff_eq.mp full]
          exact Nat.le_refl _
        rw [List.take_of_length_le len,ByteArray.data_append,Array.toList_append]
      · rw [ByteArray.data_append,Array.toList_append,ByteArray.data_extract,
          Array.toList_extract,List.extract_eq_take_drop,List.drop_zero,Nat.sub_zero]
    · have le : rateBytes ≤ n := by omega
      have takeAll : (squeezeBlock s).data.toList.length ≤ n := by rw [block_length]; exact le
      have take : Nat.min n rateBytes = rateBytes := Nat.min_eq_right le
      rw [take,ite_eq_right last,ite_eq_left (beq_self_eq_true rateBytes),ih,
        ByteArray.data_append,Array.toList_append,List.take_append,block_length,
        List.take_of_length_le takeAll,List.append_assoc]

attribute [local irreducible] squeezeLoop

private theorem squeeze_prefix (s : State) (m n : Nat) (le : m ≤ n) :
    (squeezeLoop s n (ByteArray.emptyWithCapacity n) (fuel n)).extract 0 m =
      squeezeLoop s m (ByteArray.emptyWithCapacity m) (fuel m) := by
  have monotone : fuel m ≤ fuel n := by unfold fuel rateBytes; omega
  have length : m ≤ (tape s (fuel m)).length := by rw [tape_length]; exact enough m
  obtain ⟨tail,longer⟩ := tape_extends s _ _ monotone
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,List.drop_zero,
    Nat.sub_zero,squeeze_words,squeeze_words]
  change ((tape s (fuel n)).take n).take m = (tape s (fuel m)).take m
  rw [List.take_take,Nat.min_eq_left le,longer,List.take_append_of_le_length length]

theorem shake_coherent : Coherent Sha3.shake256 := by
  intro input m n le
  unfold Sha3.shake256 BlackQuartz.Shake256.shake256
  exact squeeze_prefix _ m n le

private theorem squeeze_size (s : State) (n : Nat) :
    (squeezeLoop s n (ByteArray.emptyWithCapacity n) (fuel n)).size = n := by
  rw [ByteArray.size,← Array.length_toList,squeeze_words]
  change ((tape s (fuel n)).take n).length = n
  rw [List.length_take,tape_length,Nat.min_eq_left (enough n)]

theorem shake_size (input : ByteArray) (n : Nat) : (Sha3.shake256 input n).size = n := by
  unfold Sha3.shake256 BlackQuartz.Shake256.shake256
  exact squeeze_size _ n

end Cryptix.CertiAkita.QuadSetup

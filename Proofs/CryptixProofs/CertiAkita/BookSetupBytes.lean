import CryptixProofs.CertiAkita.BookSetupPage

/-!
# Complete candidate windows and page rejection budget

All 4,160 windows are present. A failed read therefore indicates a
noncanonical scalar. The reader may stop early, but the complete
candidate page contains at most 64 failures exactly when it succeeds.
-/

namespace Cryptix.CertiAkita.BookSetup

open BlackQuartz.Shake256 (State squeezeLoop rateBytes)

private theorem squeeze_length (s : State) (n : Nat) (acc : ByteArray) (fuel : Nat)
    (room : n ≤ fuel * 136) :
    (squeezeLoop s n acc fuel).size = acc.size + n := by
  induction fuel generalizing s n acc with
  | zero =>
    have hn : n = 0 := by omega
    simp [squeezeLoop,hn]
  | succ f ih =>
    rw [squeezeLoop]
    by_cases empty : n = 0
    · simp [empty]
    rw [ite_eq_right (by simpa using empty : ¬(n == 0) = true)]
    have rate : rateBytes = 136 := rfl
    by_cases final : n ≤ rateBytes
    · have cut : Nat.min n rateBytes = n := Nat.min_eq_left final
      rw [cut,ite_eq_left (Nat.le_refl n)]
      split
      · next full =>
        rw [ByteArray.size_append,Sha3.squeezeBlock136_size,(beq_iff_eq.mp full).trans rate]
      · rw [ByteArray.size_append,ByteArray.size_extract,Sha3.squeezeBlock136_size]
        omega
    · have cut : Nat.min n rateBytes = rateBytes := Nat.min_eq_right (by omega)
      rw [cut,ite_eq_right final,
        ite_eq_left (beq_self_eq_true rateBytes),ih _ _ _ (by omega),
        ByteArray.size_append,Sha3.squeezeBlock136_size]
      omega

theorem shake_length (bs : ByteArray) (n : Nat) : (Sha3.shake256 bs n).size = n := by
  unfold Sha3.shake256 BlackQuartz.Shake256.shake256
  have enough : n ≤ ((n + rateBytes - 1) / rateBytes + 1) * 136 := by
    unfold rateBytes
    omega
  rw [squeeze_length _ _ _ _ enough]
  exact Nat.zero_add n

theorem stream_size (i : Nat) : (stream i).size = 16 * (4096 + 64) :=
  shake_length _ _

theorem window_size (i j : Nat) (hj : j < 4096+64) :
    ((stream i).extract (16*j) (16*j+16)).size = 16 := by
  rw [ByteArray.size_extract,stream_size]
  omega

def rejections (i : Nat) : Nat :=
  (List.range (4096+64)).countP fun j => ¬ (candidate i j).isSome

theorem full_iff (i : Nat) : Full i ↔ rejections i ≤ 64 := by
  have both := List.length_eq_countP_add_countP
    (fun j => (candidate i j).isSome) (l := List.range (4096+64))
  rw [List.length_range] at both
  rw [Full,accepted,List.length_filterMap_eq_countP,rejections]
  omega

theorem page_exhausted (i : Nat) : page? i = none ↔ 64 < rejections i := by
  have h := full_iff i
  unfold Full at h
  rw [page_none_iff]
  omega

end Cryptix.CertiAkita.BookSetup

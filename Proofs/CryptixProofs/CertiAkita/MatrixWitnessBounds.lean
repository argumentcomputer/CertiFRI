import CryptixProofs.CertiAkita.MatrixWitness

/-!
# Exact signed coefficient ranges

The folded responses occupy the closed interval from −208896 to
208896. For the B and compression digits the positive endpoint is
excluded. Subtraction therefore costs 417792, 7 and 1 respectively.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128
open Fp128.CommitBinding (Stage Input)
open Fp128.QuadraticResponse (Response Within cap)
open FirstFold (Setup zCols ResponseMismatch)

theorem response_bound (a : F) (h : Within cap a) :
    -(cap : ℤ) ≤ signed a ∧ signed a ≤ cap := by
  unfold Within at h
  unfold signed
  have := a.isLt
  have enough : 2*cap < q := by decide
  split <;> omega

/-- Translating by the radius before reduction recovers the unsigned digit. -/
theorem digit_bound {m : ℕ} (room : 2*m < q) (a : F)
    (h : ∃ u, u < 2*m ∧ a = Fin.ofNat q u - Fin.ofNat q m) :
    -(m : ℤ) ≤ signed a ∧ signed a < m := by
  obtain ⟨u,hu,e⟩ := h
  have v : (a + Fin.ofNat q m).val = u := by
    rw [e, show Fin.ofNat q u - Fin.ofNat q m + Fin.ofNat q m = Fin.ofNat q u by grind only,
      Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add_eq_ite, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at v
  unfold signed
  have := a.isLt
  split at v <;> split <;> omega

theorem of_response {s : Setup} {x y : Response} (bad : ResponseMismatch s x y) :
    Relation s (difference .a (zCols x) (zCols y)) := by
  obtain ⟨ne,hx,hy,eq⟩ := bad
  refine of_images _ _ _ _ ne eq ?_
  intro j k
  change (signed (zCols x j k) - signed (zCols y j k)).natAbs ≤ 2*cap
  have := response_bound (zCols x j k) (hx j k)
  have := response_bound (zCols y j k) (hy j k)
  omega

theorem of_digits {s : Setup} (t : Stage) {x y : Input t} {m : ℕ}
    (room : 2*m < q) (radius : 2*m - 1 = limit t)
    (bad : CommitBinding.Mismatch s m x y) :
    Relation s (difference t x y) := by
  obtain ⟨ne,hx,hy,eq⟩ := bad
  refine of_images _ _ _ _ ne eq ?_
  intro j k
  have := digit_bound room (x j k) (hx j k)
  have := digit_bound room (y j k) (hy j k)
  omega

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

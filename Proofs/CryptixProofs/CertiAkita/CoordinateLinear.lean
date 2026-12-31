import CryptixProofs.CertiAkita.CoordinateInverse
import CryptixProofs.CertiAkita.FirstFoldRows
import Mathlib.Algebra.Ring.Fin

/-!
# Linearity on the two quadratic carriers and the inner image

A pair of challenges differing in one component isolates that component
in the verifier's actual row sums. The same embedded multiplier acts on
the A equation and both carrier equations.
-/

namespace Cryptix.CertiAkita.Fp128.Coordinate

open QuadraticRoot (Point Side carrier)
open scoped Fin.CommRing

abbrev Columns := Fin 52 → Poly q 512
variable {d : ℕ}

def delta (x y : Poly q d) := Poly.mix (-1) y x

theorem delta_apply (x y : Poly q d) (i : Fin d) :
    delta x y i = x i - y i := by
  rw [delta,Poly.mix,neg_one_mul,add_comm,sub_eq_add_neg]

theorem sub_eq (x y : Vector F d) : (sub x y).get = delta x.get y.get := by
  funext i
  rw [sub_get,delta_apply]

theorem delta_mul (x y t : Poly q d) :
    delta (Poly.mul x t) (Poly.mul y t) = Poly.mul (delta x y) t := by
  rw [Poly.mul_comm x t,Poly.mul_comm y t,Poly.mul_comm (delta x y) t,delta,delta,Poly.mul_mix]

theorem delta_embed (x y : Poly q 64) :
    delta (Poly.embed 8 x) (Poly.embed 8 y) = Poly.embed 8 (delta x y) := by
  funext i
  rw [delta_apply]
  unfold Poly.embed
  split <;> simp [Poly.read,delta_apply,show i.val / 8 < 64 by omega]

/-- The row sum can contain arbitrary values outside the selected
coordinate. Only equality at the other seven inputs is used. -/
theorem isolate (x y : ℕ → Poly q d) (i : Fin 8)
    (same : ∀ j : Fin 8, j ≠ i → x j.val = y j.val) :
    delta (Poly.addRows 8 x) (Poly.addRows 8 y) = delta (x i.val) (y i.val) := by
  funext k
  rw [delta,delta,Poly.mix,Poly.mix,Poly.addRows,Poly.addRows,←Poly.sum_scale,←Poly.sum_add]
  apply Poly.sum_single _ i.isLt
  intro j hj ne
  have e := same ⟨j,hj⟩ (fun h => ne (congrArg Fin.val h))
  rw [e,neg_one_mul,neg_add_cancel]

def scaled (c : Poly q 64) (x : Columns) : Columns := fun j =>
  Poly.mul (Poly.embed 8 c) (x j)

def difference (x y : Columns) : Columns := fun j => delta (x j) (y j)

theorem position_scaled (c : Poly q 64) (x : Columns) (j : ℕ) :
    position (scaled c x) j = Poly.mul (Poly.embed 8 c) (position x j) := by
  have col (k : ℕ) : Poly.column (scaled c x) k =
      Poly.mul (Poly.embed 8 c) (Poly.column x k) := by
    simp only [Poly.column,scaled]
    split <;> simp [Poly.mul_zero]
  simp only [position,col,Poly.unpack_mul]

private theorem unpack_delta (n : ℕ) (x y : ℕ → Poly q d) :
    Poly.unpack 1024 n (fun j => delta (x j) (y j)) =
      delta (Poly.unpack 1024 n x) (Poly.unpack 1024 n y) := by
  induction n generalizing x y with
  | zero => funext k; rw [delta_apply]; simp [Poly.unpack,Gadget.decode]
  | succ n ih =>
    rw [Poly.unpack_succ,Poly.unpack_succ,Poly.unpack_succ,ih (fun j => x (j+1)) (fun j => y (j+1))]
    funext k
    simp only [delta_apply,Poly.mix]
    ring

theorem position_difference (x y : Columns) (j : ℕ) :
    position (difference x y) j = delta (position x j) (position y j) := by
  have col (k : ℕ) : Poly.column (difference x y) k =
      delta (Poly.column x k) (Poly.column y k) := by
    simp only [Poly.column,difference]
    split
    · rfl
    · funext i; rw [delta_apply,sub_self]
  simp only [position,col]
  exact unpack_delta ..

theorem carrier_scaled (c : Poly q 64) (x : Columns) (p : Point) (side : Side) :
    carrier side p (scaled c x) = Poly.mul c (carrier side p x) := by
  simp only [carrier,Poly.project,position_scaled,Poly.contract_mul_embed,Poly.mul_addRows]

private theorem contract_delta (w : ℕ → F) (x y : Poly q 512) :
    Poly.contract (d := 64) 8 w (delta x y) = delta (Poly.contract (d := 64) 8 w x) (Poly.contract (d := 64) 8 w y) := by
  funext k
  simp only [Poly.contract,delta,Poly.mix]
  rw [←Poly.sum_scale,←Poly.sum_add]
  apply Poly.sum_congr
  intro i _
  unfold Poly.read
  split
  · simp only [Poly.mix]; ring
  · ring

theorem carrier_difference (x y : Columns) (p : Point) (side : Side) :
    carrier side p (difference x y) = delta (carrier side p x) (carrier side p y) := by
  simp only [carrier,Poly.project,position_difference,contract_delta]
  funext k
  simp only [delta,Poly.mix,Poly.addRows,Poly.sum_add,Poly.sum_scale]

end Cryptix.CertiAkita.Fp128.Coordinate

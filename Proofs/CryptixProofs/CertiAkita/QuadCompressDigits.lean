import Cryptix.CertiAkita.QuadCompress
import CryptixProofs.CertiAkita.QuadMatrixCommitDigits
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Negative-binary planes in bit-major order

A row of m coefficients becomes 128 planes of m bits. Regrouping
them into polynomials of dimension d preserves each plane exactly.
The negative bits recover every input as a power sum in p275.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCompress

open QuadField (p F K scalar)

theorem negative_bit (x : F) (i : Fin 128) :
    Gadget.binary 128 x i.val = if (-x).val.testBit i.val then -1 else 0 := by
  change (if i.val < 128 then
    (-1 : F) * Fin.ofNat p ((-x).val / 2^i.val % 2) - 0 else 0) = _
  rw [ite_eq_left i.isLt,Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt ((-x).val / 2^i.val) (by decide : 0 < 2)
  have alt : (-x).val / 2^i.val % 2 = 0 ∨ (-x).val / 2^i.val % 2 = 1 := by omega
  rcases alt with e | e <;> rw [e] <;> decide +kernel

theorem decode (x : F) : Gadget.decode (Fin.ofNat p 2) 128 (Gadget.binary 128 x) = x :=
  Gadget.decode_binary 128 x (by decide +kernel)

private theorem decode_sum (n : ℕ) (f : ℕ → F) :
    scalar (Gadget.decode (Fin.ofNat p 2) n f) =
      ∑ i : Fin n, (2 : K) ^ i.val * scalar (f i.val) := by
  induction n generalizing f with
  | zero => rw [Gadget.decode,QuadField.scalar_zero,Finset.univ_eq_empty,Finset.sum_empty]
  | succ n ih =>
    rw [Gadget.decode,QuadField.scalar_add,QuadField.scalar_mul,QuadField.scalar_nat,
      Nat.cast_ofNat,ih,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Finset.mul_sum]
    apply congrArg (scalar (f 0) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ',mul_assoc]

theorem recompose (x : F) :
    (∑ i : Fin 128, (2 : K) ^ i.val * scalar (Gadget.binary 128 x i.val)) = scalar x :=
  (decode_sum 128 (Gadget.binary 128 x)).symm.trans (congrArg scalar (decode x))

variable {m d n : ℕ}

def position (shape : n*d = 128*m) : Fin 128 × Fin m ≃ Fin n × Fin d :=
  (finProdFinEquiv.trans (finCongr shape.symm)).trans finProdFinEquiv.symm

theorem position_val (shape : n*d = 128*m) (i : Fin 128) (r : Fin m) :
    (position shape (i,r)).1.val*d + (position shape (i,r)).2.val = i.val*m+r.val := by
  have h := (finProdFinEquiv (m := n) (n := d)).apply_symm_apply
    (Fin.cast shape.symm (finProdFinEquiv (i,r)))
  have val := congrArg Fin.val h
  change (position shape (i,r)).2.val+d*(position shape (i,r)).1.val = r.val+m*i.val at val
  rw [Nat.mul_comm _ d,Nat.add_comm,Nat.mul_comm i.val,Nat.add_comm _ r.val]
  exact val

variable [NeZero m]

theorem digits_eq (shape : n*d = 128*m) (x : Vector F m) (i : Fin 128) (r : Fin m) :
    digits d n x (position shape (i,r)).1 (position shape (i,r)).2 =
      Gadget.binary 128 (x.get r) i.val := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have rem : (i.val*m+r.val) % m = r.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt r.isLt]
  have div : (i.val*m+r.val) / m = i.val := by
    rw [Nat.add_comm,Nat.mul_comm i.val,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt r.isLt,Nat.zero_add]
  simp only [digits,position_val shape,rem,div]

theorem digits_mem (x : Vector F m) (j : Fin n) (k : Fin d) :
    digits d n x j k = 0 ∨ digits d n x j k = -1 := by
  unfold digits
  exact (Gadget.binary_mem (q := p) 128 _ _).symm

theorem digits_recompose (shape : n*d = 128*m) (x : Vector F m) (r : Fin m) :
    (∑ i : Fin 128, (2 : K) ^ i.val *
      scalar (digits d n x (position shape (i,r)).1 (position shape (i,r)).2)) =
      scalar (x.get r) := by
  simp only [digits_eq shape]
  exact recompose _

theorem digits_injective (shape : n*d = 128*m) :
    Function.Injective (digits (m := m) d n) := by
  intro x y eq
  apply Vector.ext
  intro j hj
  let r : Fin m := ⟨j,hj⟩
  have same := digits_recompose shape x r
  rw [eq] at same
  exact QuadField.scalar_injective (same.symm.trans (digits_recompose shape y r))

end Cryptix.CertiAkita.QuadCompress

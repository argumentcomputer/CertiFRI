import Cryptix.CertiAkita.ShellBind

/-!
# Balanced digit columns and exact recoding

Each source column expands to a consecutive group of least-significant
digit planes. A recovered vector is canonical when decoding it and
repeating this expansion reproduces every digit.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

open Recover (read)

variable {d b : Nat}

def encode (radius depth : Nat) (x : Packed d b) : Packed d (depth*b) :=
  Vector.ofFn fun j => Vector.ofFn fun k =>
    Gadget.balanced radius depth (read x ⟨j.val / depth,Nat.div_lt_of_lt_mul j.isLt⟩ k)
      (j.val % depth)

def planes (depth : Nat) (y : Packed d (depth*b)) (i : Fin b) (k : Fin d) (j : Nat) : F :=
  if inside : j < depth then read y ⟨depth*i.val+j,Poly.index_lt i.isLt inside⟩ k else 0

def decode (radius depth : Nat) (y : Packed d (depth*b)) : Packed d b :=
  Vector.ofFn fun i => Vector.ofFn fun k =>
    Gadget.decode (Fin.ofNat q (2*radius)) depth (planes depth y i k)

def recoded (radius depth : Nat) (y : Packed d (depth*b)) : Bool :=
  encode radius depth (decode radius depth y) == y

theorem encoded_at (radius depth : Nat) (x : Packed d b) (j : Fin (depth*b)) (k : Fin d) :
    read (encode radius depth x) j k =
      Gadget.balanced radius depth (read x ⟨j.val / depth,Nat.div_lt_of_lt_mul j.isLt⟩ k)
        (j.val % depth) := by
  rw [Recover.read,encode,get_ofFn,get_ofFn]

theorem encoded_planes (radius depth : Nat) (x : Packed d b) (i : Fin b) (k : Fin d) :
    planes depth (encode radius depth x) i k =
      Gadget.balanced radius depth (read x i k) := by
  funext j
  rw [planes]
  split
  · next hj =>
    rw [encoded_at]
    have div : (depth*i.val+j)/depth = i.val := by
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero]
    have mod : (depth*i.val+j)%depth = j := by
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
    simp only [div,mod,Fin.eta]
  · next hj => rw [Gadget.balanced_past _ _ _ _ (Nat.le_of_not_lt hj)]

theorem decode_encode {radius depth : Nat} (positive : 0 < radius)
    (cover : q ≤ (2*radius)^depth) (x : Packed d b) :
    decode radius depth (encode radius depth x) = x := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro k hk
  rw [decode,Vector.getElem_ofFn,Vector.getElem_ofFn,encoded_planes,
    Gadget.decode_balanced _ _ _ positive cover]
  rfl

theorem recoded_iff {radius depth : Nat} (positive : 0 < radius)
    (cover : q ≤ (2*radius)^depth) (y : Packed d (depth*b)) :
    recoded radius depth y = true ↔ ∃ x : Packed d b, encode radius depth x = y := by
  rw [recoded,beq_iff_eq]
  constructor
  · exact fun e => ⟨_,e⟩
  · rintro ⟨x,rfl⟩
    rw [decode_encode positive cover]

end Cryptix.CertiAkita.Fp128.UnitShell.Bind

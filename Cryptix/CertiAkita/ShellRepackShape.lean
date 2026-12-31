import Cryptix.CertiAkita.ShellMessageMatrix
import Cryptix.CertiAkita.ShellBindDigits

/-!
# Checked shapes for balanced repacking of public shell tables

Flatten source columns in column, digit-plane, coefficient order.
Read the same sequence in block, column, coefficient order at the
next level. Equality of the exact lengths is required. No coefficient
is duplicated, dropped, filled from padding or reduced again.
-/

namespace Cryptix.CertiAkita.Shallow.ShellRepack

open Fp128 Fp128.UnitShell

structure Step where
  radius : Nat
  depth : Nat
  count : Nat
  stride : Nat
  width : Nat
  deriving DecidableEq, Repr

namespace Step

def Valid (j : Step) : Prop :=
  0 < j.radius ∧ 2*j.radius < q ∧ 0 < j.depth ∧ q ≤ (2*j.radius)^j.depth

/-- The modulus fits in 128 bits, even with binary digits. -/
def check (j : Step) : Bool :=
  decide (0 < j.radius ∧ 2*j.radius < q ∧ 0 < j.depth ∧
    q ≤ (2*j.radius)^(min j.depth 128))

theorem check_iff (j : Step) : j.check = true ↔ j.Valid := by
  rw [check,decide_eq_true_eq,Valid]
  constructor
  · rintro ⟨pos,room,depth,cover⟩
    exact ⟨pos,room,depth,Nat.le_trans cover
      (Nat.pow_le_pow_right (by omega) (Nat.min_le_left _ _))⟩
  · rintro ⟨pos,room,depth,cover⟩
    refine ⟨pos,room,depth,?_⟩
    by_cases h : j.depth ≤ 128
    · rwa [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega)]
      exact Nat.le_trans (by decide : q ≤ 2^128) (Nat.pow_le_pow_left (by omega) _)

end Step

section Group

variable {α : Type} {rows cols : Nat}

def group (x : Vector α (rows*cols)) : Vector (Vector α cols) rows :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    x[cols*i.val+j.val]'(by rw [Nat.mul_comm rows cols];exact Poly.index_lt i.isLt j.isLt)

theorem flatten_group (x : Vector α (rows*cols)) : (group x).flatten = x := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_flatten,group,Vector.getElem_ofFn,Vector.getElem_ofFn]
  simp only [Nat.div_add_mod]

theorem group_flatten (x : Vector (Vector α cols) rows) : group x.flatten = x := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  rw [group,Vector.getElem_ofFn,Vector.getElem_ofFn,Vector.getElem_flatten]
  simp only [Nat.mul_add_div (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem flatten_injective {x y : Vector (Vector α cols) rows} (eq : x.flatten = y.flatten) :
    x = y := by
  rw [←group_flatten x,←group_flatten y,eq]

end Group

variable {d n w k : Nat}

def digits (j : Step) (x : Bind.Packed d n) : Vector F (j.depth*n*d) :=
  (Bind.encode j.radius j.depth x).flatten

def stream (x : Vector (Bind.Packed d w) k) : Vector F (k*w*d) :=
  x.flatten.flatten

theorem digits_injective {j : Step} (valid : j.Valid) {x y : Bind.Packed d n}
    (eq : (digits j x).toArray = (digits j y).toArray) : x = y := by
  have same : Bind.encode j.radius j.depth x = Bind.encode j.radius j.depth y :=
    flatten_injective (Vector.toArray_inj.mp eq)
  rw [←Bind.decode_encode valid.1 valid.2.2.2 x,
    ←Bind.decode_encode valid.1 valid.2.2.2 y,same]

theorem stream_injective {x y : Vector (Bind.Packed d w) k}
    (eq : (stream x).toArray = (stream y).toArray) : x = y :=
  flatten_injective (flatten_injective (Vector.toArray_inj.mp eq))

def pack (b : Profile) (j : Step) (x : Bind.Packed d n)
    (size : j.depth*n*d = j.count*j.width*(j.stride*b.d)) :
    Vector (Recover.Columns b j.stride j.width) j.count :=
  group (group ((digits j x).cast size))

theorem stream_pack (b : Profile) (j : Step) (x : Bind.Packed d n)
    (size : j.depth*n*d = j.count*j.width*(j.stride*b.d)) :
    (stream (pack b j x size)).toArray = (digits j x).toArray := by
  rw [stream,pack,flatten_group,flatten_group,Vector.toArray_cast]

end Cryptix.CertiAkita.Shallow.ShellRepack

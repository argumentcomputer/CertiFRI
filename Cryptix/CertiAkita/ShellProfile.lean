import Cryptix.CertiAkita.UnitShell
import Cryptix.CertiAkita.ColumnWords

/-!
# Pinned signed unit challenges from a 512-bit digest

These profiles cover one unfiltered challenge per digest. The first
four 64-bit words supply the low 256 bits. A prefix of the fifth word
supplies the remaining high bits, in little-endian order.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell

open Cryptix.CertiBlake2b

inductive Profile where
  | d256 | d512 | d1024 | d2048
  deriving DecidableEq, Repr

namespace Profile

def d : Profile → Nat
  | .d256 => 256
  | .d512 => 512
  | .d1024 => 1024
  | .d2048 => 2048

def w : Profile → Nat
  | .d256 => 64
  | .d512 => 46
  | .d1024 => 38
  | .d2048 => 32

def high : Profile → Nat
  | .d256 => 11
  | .d512 => 9
  | .d1024 => 12
  | .d2048 => 9

def k (p : Profile) := 256 + p.high

theorem high_le (p : Profile) : p.high ≤ 64 := by cases p <;> decide
theorem min_bits (p : Profile) : 265 ≤ p.k := by cases p <;> decide

/-- The chosen slot width is the largest one fitting the specified shell. -/
theorem bounds (p : Profile) :
    2^p.k ≤ 2^p.w * Sparse.choose p.d p.w ∧
      2^p.w * Sparse.choose p.d p.w < 2^(p.k+1) := by
  rw [← capacity_eq]
  cases p <;> decide +kernel

/-- One fewer nonzero coefficient cannot supply 265 bits in any profile. -/
theorem predecessor (p : Profile) :
    2^(p.w-1) * Sparse.choose p.d (p.w-1) < 2^265 := by
  rw [← capacity_eq]
  cases p <;> decide +kernel

theorem weight63 :
    2^264 ≤ 2^63 * Sparse.choose 256 63 ∧ 2^63 * Sparse.choose 256 63 < 2^265 := by
  rw [← capacity_eq]
  decide +kernel

end Profile

private def appendBits {m n : Nat} (low : Fin (2^m)) (upper : Fin (2^n)) : Fin (2^(m+n)) :=
  ⟨low.val + 2^m * upper.val, by
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_right low.isLt _) ?_
    rw [Nat.add_comm, ← Nat.mul_succ, Nat.pow_add]
    exact Nat.mul_le_mul_left _ upper.isLt⟩

def slot (p : Profile) (d : Digest64) : Fin (2^p.k) :=
  let low := appendBits (Qrom.packWord d.w0 d.w1) (Qrom.packWord d.w2 d.w3)
  let upper : Fin (2^p.high) :=
    ⟨d.w4.toNat % 2^p.high, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  appendBits low upper

def draw (p : Profile) (d : Digest64) : Vector F p.d :=
  decode p.d p.w p.k (slot p d)

theorem draw_valid (p : Profile) (d : Digest64) : Valid p.w (draw p d) :=
  decode_valid p.d p.w p.k p.bounds.1 (slot p d)

theorem encode_draw (p : Profile) (d : Digest64) : encode p.w (draw p d) = (slot p d).val :=
  encode_decode p.d p.w p.k p.bounds.1 (slot p d)

end Cryptix.CertiAkita.Fp128.UnitShell

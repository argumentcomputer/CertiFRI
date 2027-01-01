import Cryptix.CertiAkita.QuadField
import Cryptix.CertiAkita.Fp128Codec

/-!
# Strict Jolt quadratic field codec

Both limbs are little-endian, with the constant first. The complete
element occupies 32 bytes. Decoding never projects a noncanonical
128-bit word into the field.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadField
open Fp128 (le le_size)

def read? (b : ByteArray) (off : Nat) : Option E := do
  let x ← Fp128.readBounded? p b off
  let y ← Fp128.readBounded? p b (off+16)
  return ⟨x,y⟩

theorem encode_size (x : E) : (encode x).size = 32 := by
  simp [encode,le_size]

theorem limb_iff (b : ByteArray) (off : Nat) (x : F) :
    Fp128.readBounded? p b off = some x ↔ b.extract off (off+16) = le 16 x.val :=
  Fp128.readBounded_iff (by decide) b off x

theorem read_iff (b : ByteArray) (off : Nat) (x : E) :
    read? b off = some x ↔ b.extract off (off+32) = encode x := by
  simp only [read?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,limb_iff]
  constructor
  · rintro ⟨a,ha,c,hc,rfl⟩
    rw [ByteArray.extract_eq_extract_append_extract (off+16) (by omega) (by omega)]
    rw [ha,hc]
    rfl
  · intro eq
    have size := congrArg ByteArray.size eq
    rw [ByteArray.size_extract,encode_size] at size
    rw [ByteArray.extract_eq_extract_append_extract (off+16) (by omega) (by omega),encode] at eq
    have bits := ByteArray.append_inj_left eq (by rw [ByteArray.size_extract,le_size]; omega)
    rw [bits,ByteArray.append_right_inj] at eq
    exact ⟨x.re,bits,x.im,eq,rfl⟩

theorem roundtrip (x : E) : read? (encode x) 0 = some x := by
  rw [read_iff]
  exact (congrArg (fun n => (encode x).extract 0 n) (encode_size x).symm).trans
    ByteArray.extract_zero_size

theorem encode_injective {x y : E} (h : encode x = encode y) : x = y := by
  exact Option.some.inj ((roundtrip x).symm.trans
    ((congrArg (fun bs => read? bs 0) h).trans (roundtrip y)))

end Cryptix.CertiAkita.QuadField

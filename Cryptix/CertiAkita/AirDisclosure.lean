import Cryptix.CertiAkita.AirGrid

/-!
# Canonical disclosure of a 512-by-32 base-field trace

Each entry occupies exactly two bytes, low byte first. The ordering
is the column-major ordering of `OuterAir.Grid`. Use `encode?` when
the caller has not already established the 16-bit bounds. The codec
does not authenticate the table or check its arithmetic.
-/

namespace Cryptix.CertiAkita.OuterAir.Disclosure

open Fp128

abbrev Grid := OuterAir.Grid
abbrev byteSize := 32768

def Small (t : Grid) : Prop := ∀ i : Fin 16384, (t.get i).val < 65536

private def byte (t : Grid) (i : Fin byteSize) : UInt8 :=
  let j : Fin 16384 := ⟨i.val/2, by have := i.isLt; unfold byteSize at *; omega⟩
  let x := (t.get j).val
  if i.val % 2 = 0 then UInt8.ofNat x else UInt8.ofNat (x / 256)

/-- Project the low sixteen bits per cell. This is exact for `Small` tables. -/
def encode (t : Grid) : ByteArray := ⟨Array.ofFn (byte t)⟩

def encode? (t : Grid) : Option ByteArray :=
  if t.all (fun x => decide (x.val < 65536)) then some (encode t) else none

private def join (a b : UInt8) : F :=
  ⟨a.toNat + 256*b.toNat, by have := a.toNat_lt; have := b.toNat_lt; unfold q; omega⟩

private def read (b : ByteArray) (h : b.size = byteSize) (i : Fin 16384) : F :=
  join (b[2*i.val]'(by unfold byteSize at h; omega))
    (b[2*i.val+1]'(by unfold byteSize at h; omega))

/-- Reject a truncated or extended disclosure before allocating the grid. -/
def decode? (b : ByteArray) : Option Grid :=
  if h : b.size = byteSize then some (Vector.ofFn (read b h)) else none

@[simp] theorem encode_size (t : Grid) : (encode t).size = byteSize :=
  Array.size_ofFn

theorem encode_iff (t : Grid) (b : ByteArray) :
    encode? t = some b ↔ Small t ∧ encode t = b := by
  have ok : t.all (fun x => decide (x.val < 65536)) = true ↔ Small t := by
    rw [Vector.all_eq_true, Small, Fin.forall_iff]
    simp only [decide_eq_true_eq]
    rfl
  simp only [encode?, ok, Option.ite_none_right_eq_some, Option.some.injEq]

theorem decode_wrong_size (b : ByteArray) (h : b.size ≠ byteSize) : decode? b = none := by
  rw [decode?, dite_eq_right h]

theorem decode_size (b : ByteArray) (t : Grid) (h : decode? b = some t) :
    b.size = byteSize := by
  unfold decode? at h
  split at h <;> first | assumption | contradiction

theorem decode_small (b : ByteArray) (t : Grid) (h : decode? b = some t) : Small t := by
  have size := decode_size b t h
  rw [decode?, dite_eq_left size] at h
  rw [← Option.some.inj h]
  intro i
  change ((Vector.ofFn (read b size))[i.val]).val < 65536
  rw [Vector.getElem_ofFn, read]
  exact (show ∀ a b : UInt8, (join a b).val < 65536 by
    intro a b; have := a.toNat_lt; have := b.toNat_lt; unfold join; dsimp only; omega) _ _

private theorem byte_at (t : Grid) (j : Nat) (hj : j < (encode t).size) :
    (encode t)[j] = byte t ⟨j, by simpa using hj⟩ := by
  simp only [encode, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]

private theorem low (t : Grid) (i : Fin 16384) :
    (encode t)[2*i.val]'(by rw [encode_size]; unfold byteSize; omega) =
      UInt8.ofNat (t.get i).val := by
  rw [byte_at]
  simp [byte, show 2*i.val % 2 = 0 by omega, show 2*i.val / 2 = i.val by omega]

private theorem high (t : Grid) (i : Fin 16384) :
    (encode t)[2*i.val+1]'(by rw [encode_size]; unfold byteSize; omega) =
      UInt8.ofNat ((t.get i).val / 256) := by
  rw [byte_at]
  simp [byte, show (2*i.val+1) / 2 = i.val by omega]

theorem decode_encode (t : Grid) (small : Small t) : decode? (encode t) = some t := by
  rw [decode?, dite_eq_left (encode_size t)]
  apply congrArg some
  apply Vector.ext
  intro j hj
  let i : Fin 16384 := ⟨j,hj⟩
  rw [Vector.getElem_ofFn]
  change read (encode t) (encode_size t) i = t.get i
  rw [read, low, high]
  apply Fin.ext
  simp only [join, UInt8.toNat_ofNat']
  have := small i
  omega

/-- Every individual byte is recovered, including both bytes of the
last cell. No two different byte strings can decode to the same grid. -/
theorem encode_decode (b : ByteArray) (t : Grid) (h : decode? b = some t) :
    encode t = b := by
  have size := decode_size b t h
  rw [decode?, dite_eq_left size] at h
  rw [← Option.some.inj h]
  apply ByteArray.ext_getElem ((encode_size _).trans size.symm)
  intro j _ hj
  obtain ⟨i, e⟩ : ∃ i : Fin 16384, j = 2*i.val ∨ j = 2*i.val+1 := by
    unfold byteSize at size
    exact ⟨⟨j/2, by omega⟩, by dsimp only; omega⟩
  have get : (Vector.ofFn (read b size)).get i = read b size i :=
    Vector.getElem_ofFn i.isLt
  have inv (a c : UInt8) :
      UInt8.ofNat (join a c).val = a ∧ UInt8.ofNat ((join a c).val / 256) = c := by
    have := a.toNat_lt
    have := c.toNat_lt
    constructor <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat', join] <;> omega
  rcases e with rfl | rfl
  · rw [low, get, read]
    exact (inv _ _).1
  · rw [high, get, read]
    exact (inv _ _).2

theorem decode_iff (b : ByteArray) (t : Grid) :
    decode? b = some t ↔ Small t ∧ encode t = b :=
  ⟨fun h => ⟨decode_small b t h, encode_decode b t h⟩,
    fun ⟨hs, he⟩ => he ▸ decode_encode t hs⟩

end Cryptix.CertiAkita.OuterAir.Disclosure

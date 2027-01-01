import Cryptix.CertiAkita.UnitShell

/-!
# Root slots for the unfiltered fp128_dense coefficient-packing rows

The 28-, 30- and 32-variable roots have 512, 1,024 and 2,048
live blocks. Each has one claim. A slot starts with the sign bits and
continues with the colex position rank. The sampler's rank width is
the floor of the base-two logarithm of the rank space. The selected
power-of-two subset needs no reduction or operator-norm filtering.
-/

namespace Cryptix.CertiAkita.BookSparse

open Fp128 (F)
open Fp128

structure Geometry where
  dimension : Nat
  count : Nat
  units : Nat
  doubles : Nat
  rankBits : Nat
  deriving DecidableEq, Repr

def Geometry.slotBits (g : Geometry) := g.units + g.doubles + g.rankBits

def Geometry.tapeBytes (g : Geometry) := ((g.count * g.slotBits + 63) / 64) * 8

def nv28 : Geometry := ⟨64,512,31,10,87⟩
def nv30 : Geometry := ⟨128,1024,31,0,98⟩
def nv32 : Geometry := { nv30 with count := 2048 }

def geometry? (n : Nat) : Option Geometry :=
  if n = 30 then some nv30 else if n = 28 then some nv28 else if n = 32 then some nv32 else none

theorem sizes :
    nv28.slotBits = 128 ∧ nv28.tapeBytes = 8192 ∧
    nv30.slotBits = 129 ∧ nv30.tapeBytes = 16512 ∧
    nv28.count * nv28.slotBits = 8 * nv28.tapeBytes ∧
    nv30.count * nv30.slotBits = 8 * nv30.tapeBytes := by decide

theorem sizes32 :
    nv32.slotBits = 129 ∧ nv32.tapeBytes = 33024 ∧
    nv32.count * nv32.slotBits = 8 * nv32.tapeBytes := by decide

theorem width28 :
    2^128 ≤ 2^41 * (Sparse.choose 64 31 * Sparse.choose 33 10) ∧
    2^41 * (Sparse.choose 64 31 * Sparse.choose 33 10) < 2^129 :=
  Sparse.slot_width

theorem width30 :
    2^129 ≤ 2^31 * Sparse.choose 128 31 ∧
    2^31 * Sparse.choose 128 31 < 2^130 := by
  rw [←UnitShell.capacity_eq]
  decide +kernel

def slot28 (bs : ByteArray) (i : Nat) : Nat := Sparse.word bs (16*i) 16

/-- The first bit advances one bit inside its byte per slot. Every
129-bit read fits in 17 consecutive bytes, even at bit offset seven. -/
def slot30 (bs : ByteArray) (i : Nat) : Fin (2^129) :=
  let start := 129*i
  let raw := Sparse.word bs (start / 8) 17
  ⟨(raw >>> (start % 8)) % 2^129, Nat.mod_lt _ (by decide)⟩

theorem fits28 (i : Fin 512) : 16*i.val + 16 ≤ 8192 := by omega

theorem fits30 (i : Fin 1024) : 129*i.val / 8 + 17 ≤ 16512 := by omega

theorem fits32 (i : Fin 2048) : 129*i.val / 8 + 17 ≤ 33024 := by omega

def row28 (bs : ByteArray) (i : Nat) := Sparse.candidate (slot28 bs i)

def row30 (bs : ByteArray) (i : Nat) := UnitShell.decode 128 31 129 (slot30 bs i)

theorem row28_valid (bs : ByteArray) (i : Nat) : Sparse.Valid (row28 bs i) :=
  Sparse.candidate_valid _ (Sparse.word_bound bs (16*i) 16)

theorem row30_valid (bs : ByteArray) (i : Nat) : UnitShell.Valid 31 (row30 bs i) :=
  UnitShell.decode_valid 128 31 129 width30.1 (slot30 bs i)

theorem row28_rank (bs : ByteArray) (i : Nat) :
    Sparse.encodeCandidate (row28 bs i) = slot28 bs i :=
  Sparse.encode_candidate _ (Sparse.word_bound bs (16*i) 16)

theorem row30_rank (bs : ByteArray) (i : Nat) :
    UnitShell.encode 31 (row30 bs i) = (slot30 bs i).val :=
  UnitShell.encode_decode 128 31 129 width30.1 (slot30 bs i)

end Cryptix.CertiAkita.BookSparse

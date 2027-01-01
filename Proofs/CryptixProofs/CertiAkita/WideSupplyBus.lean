import CryptixProofs.CertiAkita.WideLimbBridge
import Cryptix.CertiWHIR.Hop4Air

/-!
# Exact XOR bus support for wide CPU and memory rows

Each positive demand has multiplicity one. Repetition is allowed.
The negative terms use the actual virtual-table tuple and a witness
multiplicity. Every table position is valid even if the multiplicity
is zero. The total list length bounds the count of any one positive
fingerprint below the characteristic.

The premise is balance grouped by the formal fingerprint polynomial.
Deriving this premise from sampled rational checks requires a separate
LogUp argument.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark.Model (Balanced fpPoly)
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagXor selTCore selSubLut)
open Cryptix.CertiWHIR.Hop4Air (selCpuAlu selCpuMemExt selCpuIo selMem)
open Cryptix.CertiWHIR.Blake2b512Air (xorLutTriple)
open Cryptix.CertiWHIR.Exec.Blake2b512AirSound (xorLutTriple_sound)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_ofNat toZMod_injective
  balanced_mem_of_positive_query fpPoly_eq_iff_of_length_eq)
open WideLimb (Checked24 Checked32 addressHigh upperByte32 supplied rowBits row_bit)
open scoped Classical

abbrev Row := MacroRow Goldilocks
abbrev Triple := Goldilocks × Goldilocks × Goldilocks
abbrev Item := Fp5Model × List Fp5Model

def embed (x : Goldilocks) := Fp5Model.embed x.toZMod

theorem embed_injective : Function.Injective embed :=
  fun _ _ h => toZMod_injective (congrArg Fp5Model.c0 h)

def encode (x : Triple) : List Fp5Model :=
  [tagXor,embed x.1,embed x.2.1,embed x.2.2]

theorem encode_injective : Function.Injective encode := by
  intro x y h
  simp only [encode,List.cons.injEq] at h
  exact Prod.ext (embed_injective h.2.1)
    (Prod.ext (embed_injective h.2.2.1) (embed_injective h.2.2.2.1))

def byte (x : Goldilocks) : Triple := (x,0,x)

/-- The full macro-row index is allowed. Only its low twelve bits
are used by the table. The two paired LogUp slots 14 and 15 are
included alongside every single slot. -/
structure Slot where
  index : ℕ
  slot : Fin 16
  mult : Goldilocks

def Slot.triple (s : Slot) : Triple := xorLutTriple (rowBits s.index) s.slot

def Slot.item (s : Slot) : Item := (-embed s.mult,encode s.triple)

/-- A real table row supplies a canonical byte even if its index is
larger than 4095. The virtual table repeats on the Boolean cube. -/
theorem Slot.supplied {s : Slot} {x : Goldilocks} (eq : s.triple = byte x) :
    WideLimb.supplied x := by
  have h := xorLutTriple_sound s.index (rowBits s.index) (row_bit s.index) s.slot
  unfold Slot.triple byte at eq
  rw [eq] at h
  exact (WideLimb.supplied_iff x).mpr ⟨_,h.1,by rw [h.2.2.2.1,toZMod_ofNat]⟩

def items (demands : List Triple) (table : List Slot) : List Item :=
  (demands.map fun x => ((1 : Fp5Model),encode x)) ++ table.map Slot.item

theorem encode_length (x : Triple) : (encode x).length = 4 := rfl

private theorem same_encoding {x y : Triple} (h : fpPoly (encode x) = fpPoly (encode y)) :
    encode x = encode y :=
  (fpPoly_eq_iff_of_length_eq ((encode_length x).trans (encode_length y).symm)).mp h

attribute [local irreducible] Slot.triple encode

variable {demands : List Triple} {table : List Slot} {x : Triple}

theorem present (balanced : Balanced (items demands table))
    (short : (items demands table).length < Goldilocks.order) (hit : x ∈ demands) :
    ∃ s ∈ table, s.triple = x := by
  let supported : Set (List Fp5Model) := {t | ∃ s ∈ table, encode s.triple = t}
  have only : ∀ it ∈ items demands table, fpPoly it.2 = fpPoly (encode x) →
      it.1 = 1 ∨ encode x ∈ supported := by
    intro it mem he
    rcases List.mem_append.mp mem with hd | hs
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hd
      exact .inl rfl
    · obtain ⟨s,slot_mem,rfl⟩ := List.mem_map.mp hs
      have eq := same_encoding (x := s.triple) (y := x) he
      exact .inr ⟨s,slot_mem,eq⟩
  have pos : 0 < ((items demands table).filter fun it =>
      decide (fpPoly it.2 = fpPoly (encode x))).length := by
    rw [List.length_pos_iff_exists_mem]
    refine ⟨(1,encode x),List.mem_filter.mpr ⟨?_,by simp⟩⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hit,rfl⟩)
  have size := (List.length_filter_le (fun it : Item =>
    decide (fpPoly it.2 = fpPoly (encode x))) (items demands table)).trans_lt short
  have found : encode x ∈ supported :=
    balanced_mem_of_positive_query balanced only pos size
  obtain ⟨s,mem,eq⟩ := found
  exact ⟨s,mem,encode_injective eq⟩

theorem checked_byte {v : Goldilocks} (balanced : Balanced (items demands table))
    (short : (items demands table).length < Goldilocks.order) (hit : byte v ∈ demands) :
    supplied v := by
  obtain ⟨_,_,eq⟩ := present balanced short hit
  exact Slot.supplied eq

end Cryptix.CertiAkita.WideSupply
